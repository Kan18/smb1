import Smb.Hardware.Ppu.Spec
import Std.Tactic.BVDecide

/-!
# The scheduler: `sched`, the sprite-event positions, one event

There is no `dead = 0` and no `unmodelled` premise. The pending sprite events
are tracked (`fpos ≤ hitPos`, `fpos ≤ overflowPos`), which needs the bounds on `lineHit` and
`spriteOverflow` below; a measure `mu` bounds the events at one position.
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

/-! ## Sprite-event positions -/

/-- The start of the current line. -/
abbrev lstart (s : NES) : UInt32 := line0 s + s.line * 341

theorem lineHit_bound (s : NES) (fx : UInt32) (hl : s.line < 240) (hk : s.skipped ≤ 1) :
    lineHit s fx = NONE ∨ (lstart s + fx + 4 ≤ lineHit s fx ∧ lineHit s fx ≤ lstart s + 258) := by
  unfold lineHit
  split
  · exact Or.inl rfl
  · generalize hf : (List.range 8).findSome? _ = o
    cases o with
    | none => exact Or.inl rfl
    | some v =>
      right
      simp only [Option.getD_some]
      obtain ⟨i, hi, hv⟩ := List.exists_of_findSome?_eq_some hf
      simp only [List.mem_range] at hi
      dsimp only at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩ := hc
        have hi8 : i.toUInt32 < 8 := by
          have : i.toUInt32 = UInt32.ofNat i := rfl
          rw [this]; exact UInt32.lt_iff_toNat_lt.mpr (by simp; omega)
        have hsp : s.sp0x.toUInt32 ≤ 0xFFFF := by
          have := s.sp0x.toNat_lt
          exact UInt32.le_iff_toNat_le.mpr (by simp [UInt16.toNat_toUInt32]; omega)
        simp only [lstart, line0] at *
        revert hl hk h1 h2 hi8 hsp
        generalize s.line = l; generalize s.skipped = k; generalize s.sp0x.toUInt32 = sx
        generalize i.toUInt32 = j
        bv_decide
      · simp at hv

theorem spriteOverflow_go (s : NES) (hl : s.line < 240) (hk : s.skipped ≤ 1) :
    ∀ (n i m c : Nat) (dot : UInt32), 66 ≤ dot →
      spriteOverflow.go s n i m c dot = NONE ∨
      (lstart s + 67 ≤ spriteOverflow.go s n i m c dot ∧ spriteOverflow.go s n i m c dot ≤ lstart s + 257) := by
  have key : ∀ d : UInt32, 66 ≤ d → d ≤ 256 →
      lstart s + 67 ≤ line0 s + s.line * 341 + d + 1 ∧ line0 s + s.line * 341 + d + 1 ≤ lstart s + 257 := by
    intro d h1 h2
    simp only [lstart, line0]
    revert hl hk h1 h2
    generalize s.line = l; generalize s.skipped = k; generalize d = d
    bv_decide
  intro n
  induction n with
  | zero => intros; exact Or.inl rfl
  | succ n ih =>
    intro i m c dot hd
    simp only [spriteOverflow.go]
    split
    · exact Or.inl rfl
    · rename_i hdot
      have hdot' : dot ≤ 256 := by revert hdot; generalize dot = d; bv_decide
      have h2 : 66 ≤ dot + 2 := by revert hd hdot'; generalize dot = d; bv_decide
      have h8 : 66 ≤ dot + 8 := by revert hd hdot'; generalize dot = d; bv_decide
      repeat' split
      all_goals first
        | exact Or.inr (key dot hd hdot')
        | exact ih _ _ _ _ h2
        | exact ih _ _ _ _ h8
        | skip

theorem spriteOverflow_bound (s : NES) (hl : s.line < 240) (hk : s.skipped ≤ 1) :
    spriteOverflow s = NONE ∨ (lstart s + 67 ≤ spriteOverflow s ∧ spriteOverflow s ≤ lstart s + 257) := by
  unfold spriteOverflow
  split
  · exact Or.inl rfl
  · exact spriteOverflow_go s hl hk 64 0 0 0 66 (by decide)

/-! ## `sched` -/

/-- The valid event indices (5 is skipped by `sched`). -/
def VIdx (e : UInt8) : Prop := e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6 ∨ e = 7

theorem min3 (a h o : UInt32) : min a (min h o) ≤ a ∧ min a (min h o) ≤ h ∧ min a (min h o) ≤ o ∧
    (min a (min h o) = a ∨ min a (min h o) = h ∨ min a (min h o) = o) := by
  have hm : ∀ x y : UInt32, min x y = if x ≤ y then x else y := fun _ _ => rfl
  simp only [hm]
  split <;> split <;> (try split) <;> simp_all <;> bv_decide

theorem sched_eq (y : NES) (hi : VIdx y.evIdx) (hp : phPos y y.evIdx ≠ NONE) :
    sched y = { y with nextEv := min (phPos y y.evIdx) (min y.hitPos y.overflowPos) } := by
  have h2 : ¬ (y.evIdx ≥ 8) := by rcases hi with e | e | e | e | e | e | e <;> rw [e] <;> decide
  have h3 : (phPos y y.evIdx != NONE) = true := by simpa using hp
  simp only [sched, sched.go, h2, h3, ite_false, ite_true]

theorem sched_five (y : NES) (h5 : y.evIdx = 5) (hp : phPos { y with evIdx := 6 } 6 ≠ NONE) :
    sched y = sched { y with evIdx := 6 } := by
  have h3 : (phPos { y with evIdx := 6 } 6 != NONE) = true := by simpa using hp
  have h4 : ¬ ((6 : UInt8) ≥ 8) := by decide
  have h7 : (phPos y 5 != NONE) = false := by simp [phPos]
  have h8 : y.evIdx + 1 = 6 := by rw [h5]; rfl
  simp [sched, sched.go, h5, h7, h3]

end Smb.Hardware.Ppu

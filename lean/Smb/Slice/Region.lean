import Smb.Mach.Abs
import Smb.Mach.Transfer

/-!
# A checked table along a `Mach δ` run

`minv_step` is one instruction. Here: the invariant along every prefix of a run until the table's exit, the `ctrl`
fact that comes with each step, and small facts about boxes and runs that the slice uses.
-/
namespace Smb.Slice
open Smb.Abs Smb.Mach Smb.Plan

variable {δ : Type} [Device δ]

theorem run_succ (j : Nat) (t : Plan.Mach δ) : Plan.Mach.run (j + 1) t = (CPU.step.run (Plan.Mach.run j t)).2 := by
  rw [mach_run_add]; rfl

theorem plain_run_succ (j : Nat) (u : Plain) : Plain.run (j + 1) u = (CPU.step.run (Plain.run j u)).2 := by
  rw [plain_run_add]; rfl

/-- **Along a run.** A table `checkM` accepts keeps its invariant at every instruction boundary up to and including
the first visit to an exit; and each step before it either keeps `ctrl` or leaves NMIs off. -/
theorem minv_run {rom : UInt16 → UInt8} {exit prot : UInt16 → Bool} {g : Global} {T : Table} {ram0 : UInt16 → UInt8}
    (hchk : checkM rom exit prot g T = true) (htop : gAt g 0x300 = .top) (htop2 : gAt g 0x340 = .top)
    (t : Plan.Mach δ) (h : MInv rom prot g ram0 T t) :
    ∀ j, (∀ i, i < j → exit (Plan.Mach.run i t).p.regs.pc = false) →
      MInv rom prot g ram0 T (Plan.Mach.run j t) ∧
      ∀ i, i < j → ((Plan.Mach.run (i + 1) t).ctrl = (Plan.Mach.run i t).ctrl ∨
        (Plan.Mach.run (i + 1) t).ctrl &&& 0x80 = 0)
  | 0, _ => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, hx => by
    obtain ⟨hj, hc⟩ := minv_run hchk htop htop2 t h j (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have hs := minv_step hchk hj (hx j (Nat.lt_succ_self j)) (assumedOk_of_top htop htop2 _)
    rw [run_succ]
    refine ⟨hs.1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hc i hi
    · rw [run_succ]; exact hs.2

/-- A step that keeps `ctrl` or leaves NMIs off does not turn them on. -/
theorem not_on {c c' : UInt8} (h : c' = c ∨ c' &&& 0x80 = 0) (h0 : (c &&& 0x80 != 0) = false) :
    (c' &&& 0x80 != 0) = false := by
  rcases h with rfl | h
  · exact h0
  · simp [h]

/-- The `Plain` state of an invariant state. -/
theorem minv_holds {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {T : Table} {ram0 : UInt16 → UInt8}
    {t : Plan.Mach δ} (h : MInv rom prot g ram0 T t) : ∃ b ∈ T.at t.p.regs.pc, Holds prot g ram0 b t.p := h.2

/-- A box containing `e` allows what `e` allows. -/
theorem holds_le {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {e c : Box} {s : Plain}
    (hle : Box.le g e c = true) (h : Holds prot g ram0 e s) : Holds prot g ram0 c s := by
  simp only [Box.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨⟨hpc, hs⟩, ha⟩, hx⟩, hy⟩, hp⟩, hcells⟩ := hle
  exact {
    pc := by rw [h.pc, hpc]
    sp := by rw [h.sp, hs]
    a := VS.sub_sound ha h.a
    x := VS.sub_sound hx h.x
    y := VS.sub_sound hy h.y
    p := VS.sub_sound hp h.p
    i := h.i
    bad := h.bad
    cells := fun d hd => by simpa [applyW] using cellCovered_sound h (hcells d hd)
    glob := h.glob
    frame := h.frame }

/-- A RAM byte a box bounds. -/
theorem cell_mem {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {b : Box} {s : Plain}
    (hc : Code rom s) (h : Holds prot g ram0 b s) {a : UInt16} (ha : a < 0x800) {V : VS}
    (hs : (readVS rom g b a).sub V = true) : V.mem (s.ram a) = true := by
  have h1 := VS.sub_sound hs (readVS_sound hc h a)
  have e1 : Plain.inRam a = true := by
    simp only [Plain.inRam, decide_eq_true_eq]; revert ha; bv_decide
  have e2 : a &&& 0x7FF = a := by revert ha; bv_decide
  simpa [Plain.memRead, e1, e2] using h1

theorem cell_eq {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {b : Box} {s : Plain}
    (hc : Code rom s) (h : Holds prot g ram0 b s) {a : UInt16} (ha : a < 0x800) {v : UInt8}
    (hs : (readVS rom g b a).sub (.set [v]) = true) : s.ram a = v := by
  have := cell_mem hc h ha hs
  simpa [VS.mem] using this

/-! ## First visits -/

theorem first_hit {P : Nat → Prop} [DecidablePred P] :
    ∀ n, (∃ i, i ≤ n ∧ P i) → ∃ j, j ≤ n ∧ P j ∧ ∀ i, i < j → ¬ P i
  | 0, ⟨i, hi, hp⟩ => ⟨0, Nat.le_refl _, by rw [Nat.le_zero.mp hi] at hp; exact hp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hex => by
    by_cases h : ∃ i, i ≤ n ∧ P i
    · obtain ⟨j, hj, hp, hm⟩ := first_hit n h
      exact ⟨j, Nat.le_succ_of_le hj, hp, hm⟩
    · obtain ⟨i, hi, hp⟩ := hex
      have hin : i = n + 1 := by
        rcases Nat.lt_or_ge n i with h1 | h1
        · omega
        · exact absurd ⟨i, h1, hp⟩ h
      subst hin
      exact ⟨n + 1, Nat.le_refl _, hp, fun i hi hpi => h ⟨i, Nat.le_of_lt_succ hi, hpi⟩⟩

/-! ## `runTo` as a number of instructions -/

theorem runTo_eq_run (stop : UInt16) :
    ∀ (n : Nat) (s : Plain), ∃ r, r ≤ n ∧ ((CPU.runTo (σ := Plain) stop n).run s).2 = Plain.run r s ∧
      ∀ q, q < r → (Plain.run q s).regs.pc ≠ stop
  | 0, s => ⟨0, Nat.le_refl _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, s => by
    have hregs : Bus.regs s = s.regs := rfl
    by_cases hx : s.regs.pc = stop
    · refine ⟨0, Nat.zero_le _, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      simp only [CPU.runTo, CPU.getRegs, hregs, hx, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, StateT.run]
      rfl
    · obtain ⟨r, hr, he, hne⟩ := runTo_eq_run stop n (CPU.step.run s).2
      refine ⟨r + 1, Nat.succ_le_succ hr, ?_, ?_⟩
      · have : ((CPU.runTo (σ := Plain) stop (n + 1)).run s).2 = ((CPU.runTo (σ := Plain) stop n).run (CPU.step.run s).2).2 := by
          simp only [CPU.runTo, CPU.getRegs, hregs, hx, ↓reduceIte, bind, StateT.bind, StateT.run]
          cases he : CPU.step s with
          | mk u t => rfl
        rw [this, he]; rfl
      · intro q hq
        cases q with
        | zero => exact hx
        | succ q => exact hne q (Nat.lt_of_succ_lt_succ hq)

theorem runTo_at (stop : UInt16) (n : Nat) (s : Plain) (h : s.regs.pc = stop) :
    ((CPU.runTo (σ := Plain) stop n).run s).2 = s := by
  cases n with
  | zero => rfl
  | succ n =>
    have hregs : Bus.regs s = s.regs := rfl
    simp only [CPU.runTo, CPU.getRegs, hregs, h, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, StateT.run]

end Smb.Slice

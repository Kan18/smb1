import Smb.Hardware.RegPc
import Smb.Routine.AbsCheck
import Smb.Mach.Transfer
import Smb.Slice.Region

/-!
# Segment contracts: the form every piece of the play run is proved in

A handler run is cut into **segments** at fixed program counters. Each segment, functional or
plumbing ("leaves"), is proved as one `SegOk`: from every state its precondition accepts, for
every device, every prefix that has not yet reached the segment's `stop` address is not `bad` and
consists of `Good` instructions; and a state at `stop` satisfies the postcondition, relative to the
start.

`Good` is what `RegPc` asks of one instruction outside the handler's first five and its tail: it
starts in ROM, it is not the area clear's call (`$90CC`; makes `Reg` clause 2 vacuous), it is not a
read-modify-write of PPU register 0, and it leaves NMIs off. `regPc_of_good` turns good instructions
into `RegPc`; `seg_comp` chains two segments.

Preconditions and postconditions are on `Plan.Core` (the CPU side), so they do not mention the device.
-/
namespace Smb.Sim
open Smb.Plan Smb.Hardware

variable {δ : Type} [Device δ]

/-- Instruction `j` of the run from `t` is good. -/
def Good (t : Mach δ) (j : Nat) : Prop :=
  0x8000 ≤ pcAt t j ∧ pcAt t j ≠ 0x90CC ∧ ¬ RmwCtrl t j ∧ nmiOn t (j + 1) = false

/-- **A segment contract**, for every device. Every prefix of the run from a state `Pre` accepts that
has not reached `stop` is not `bad`, good, and runs at program counters in `Dom`; if the run is at
`stop`, `Post start now` holds. A segment that never reaches `stop` (a loop on a device read)
satisfies it by the first part alone. `Dom` is what lets two segments be chained (`seg_comp`). -/
def SegOk (Pre : Plan.Core → Prop) (Dom : UInt16 → Bool) (stop : UInt16) (Post : Plan.Core → Plan.Core → Prop) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
    (Mach.run k t).p.bad = false ∧ (∀ j, j < k → Good t j ∧ Dom (pcAt t j) = true) ∧
    (pcAt t k = stop → Post t.core (Mach.run k t).core)

/-! ## The frame every segment starts and ends in -/

/-- The cartridge's bytes. -/
def romB : UInt16 → UInt8 := Smb.Abs.romOf Smb.prg

/-- The CPU-side facts every segment boundary of the play run carries: at `pc`, the cartridge in ROM,
not `bad`, I flag set, NMIs off, stack pointer `s`. -/
structure At (pc : UInt16) (s : UInt8) (c : Plan.Core) : Prop where
  pc : c.p.regs.pc = pc
  code : Smb.Abs.Code romB c.p
  bad : c.p.bad = false
  i : c.p.regs.p &&& 4 ≠ 0
  nmiOff : c.ctrl &&& 0x80 = 0
  sp : c.p.regs.s = s

/-- The stack bytes a callee entered with `S = s` may write, `depth` deep: `$0100 + s - depth + 1` up to
`$0100 + s` (no wrap: the play run's stack is shallow). -/
def stackArea (s : UInt8) (depth : Nat) (a : UInt16) : Prop :=
  0x100 + s.toNat + 1 ≤ a.toNat + depth ∧ a.toNat ≤ 0x100 + s.toNat

/-- **A leaf contract.** The leaf is entered by the `jsr` at `site` with `S = s` and returns to `site + 3`
with `S = s`. `P` is its precondition on RAM, `F` its footprint (RAM it may write besides `depth + 2`
stack bytes below `S`), `Q old new` its postcondition. Every other RAM byte below `$0800` is unchanged.
A, X, Y and the flags other than I are unspecified at the return. -/
def LeafOk (site : UInt16) (s : UInt8) (depth : Nat) (Dom : UInt16 → Bool) (P : (UInt16 → UInt8) → Prop)
    (F : UInt16 → Bool) (Q : (UInt16 → UInt8) → (UInt16 → UInt8) → Prop) : Prop :=
  SegOk (fun c => At site s c ∧ s.toNat ≥ depth + 2 ∧ P c.p.ram) Dom (site + 3)
    (fun c c' => At (site + 3) s c' ∧ Q c.p.ram c'.p.ram ∧
      ∀ a : UInt16, a < 0x800 → F a = false → ¬ stackArea s (depth + 2) a → c'.p.ram a = c.p.ram a)

/-! ## Chaining -/

theorem pcAt_add (t : Mach δ) (i j : Nat) : pcAt t (i + j) = pcAt (Mach.run i t) j := by
  unfold pcAt; rw [Smb.Mach.mach_run_add]

theorem good_add (t : Mach δ) (i j : Nat) : Good t (i + j) ↔ Good (Mach.run i t) j := by
  unfold Good nmiOn RmwCtrl
  rw [pcAt_add, show i + j + 1 = i + (j + 1) by omega, Smb.Mach.mach_run_add, Smb.Mach.mach_run_add]

/-- **Two segments in a row.** The first one's postcondition gives the second one's precondition,
and the first one never runs at the second one's `stop`. -/
theorem seg_comp {P₁ : Plan.Core → Prop} {D₁ D₂ : UInt16 → Bool} {s₁ s₂ : UInt16} {Q₁ Q₂ : Plan.Core → Plan.Core → Prop}
    {P₂ : Plan.Core → Prop} (h₁ : SegOk P₁ D₁ s₁ Q₁) (h₂ : SegOk P₂ D₂ s₂ Q₂)
    (hlink : ∀ c c', P₁ c → Q₁ c c' → P₂ c') (hdom : D₁ s₂ = false) (hne : s₁ ≠ s₂) :
    SegOk P₁ (fun a => D₁ a || a == s₁ || D₂ a) s₂ (fun c c'' => ∃ c', Q₁ c c' ∧ Q₂ c' c'') := by
  intro δ _ t hp k hk
  by_cases hhit : ∃ j, j ≤ k ∧ pcAt t j = s₁
  · -- the first segment ends at `j₁`, the first visit to `s₁`
    classical
    obtain ⟨j₁, hj₁k, hj₁, hmin⟩ := Smb.Slice.first_hit k hhit
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp j₁ (fun j hj => hmin j hj)
    have hq₁ := q₁ hj₁
    have hp₂ : P₂ (Mach.run j₁ t).core := hlink _ _ hp hq₁
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj₁k
    have hk₂ : ∀ j, j < d → pcAt (Mach.run j₁ t) j ≠ s₂ := fun j hj => by
      rw [← pcAt_add]; exact hk _ (by omega)
    obtain ⟨b₂, g₂, q₂⟩ := h₂ δ (Mach.run j₁ t) hp₂ d hk₂
    refine ⟨by rw [Smb.Mach.mach_run_add]; exact b₂, fun j hj => ?_, fun hs => ?_⟩
    · rcases Nat.lt_or_ge j j₁ with hlt | hge
      · obtain ⟨g, dm⟩ := g₁ j hlt
        exact ⟨g, by simp [dm]⟩
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨g, dm⟩ := g₂ e (by omega)
        refine ⟨(good_add t j₁ e).2 g, ?_⟩
        rw [pcAt_add]; simp [dm]
    · rw [pcAt_add] at hs
      exact ⟨_, hq₁, by rw [Smb.Mach.mach_run_add]; exact q₂ hs⟩
  · -- the first segment has not ended: everything is in its domain, and `s₂` is not reached
    have hk₁ : ∀ j, j < k → pcAt t j ≠ s₁ := fun j hj h => hhit ⟨j, by omega, h⟩
    obtain ⟨b₁, g₁, -⟩ := h₁ δ t hp k hk₁
    refine ⟨b₁, fun j hj => ⟨(g₁ j hj).1, by simp [(g₁ j hj).2]⟩, fun hs => ?_⟩
    exfalso
    -- at `k` the run is at `s₂`; one more step of segment 1 shows `pcAt t k ∈ D₁` unless it is `s₁`
    have hns : pcAt t k ≠ s₁ := fun h => hhit ⟨k, Nat.le_refl _, h⟩
    obtain ⟨-, g₁', -⟩ := h₁ δ t hp (k + 1) (fun j hj => by
      rcases Nat.lt_or_ge j k with h | h
      · exact hk₁ j h
      · have : j = k := by omega
        subst this; exact hns)
    have := (g₁' k (by omega)).2
    rw [hs, hdom] at this; cases this

theorem seg_mono {P : Plan.Core → Prop} {D D' : UInt16 → Bool} {s : UInt16} {Q Q' : Plan.Core → Plan.Core → Prop}
    (h : SegOk P D s Q) (hD : ∀ a, D a = true → D' a = true) (hQ : ∀ c c', P c → Q c c' → Q' c c') :
    SegOk P D' s Q' := by
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := h δ t hp k hk
  exact ⟨b, fun j hj => ⟨(g j hj).1, hD _ (g j hj).2⟩, fun e => hQ _ _ hp (q e)⟩

end Smb.Sim

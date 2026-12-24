import Smb.Plan.Mach
import Std.Tactic.BVDecide

/-!
# `Mach δ` runs CPU code exactly like `Plain` on RAM and ROM

`MSim m₁ m₂` says: whenever the `Plain` program `m₂` does not go `bad`, the `Mach δ` program `m₁` returns the
same value and leaves the `Plain` component of the machine exactly where `m₂` leaves it (registers, RAM, ROM,
cycle count, and `bad = false`), and leaves `ctrl` alone (all its writes are to RAM). The device may change.

There is no relation to maintain: the `Plain` component of a `Mach δ` state *is* a `Plain` state. The proof
pattern is `Smb.Refine`'s (`Sim`, `sim_tac`), with `Mach δ` in place of the full NES; the per-opcode lemmas
are in `Smb.Mach.SimExec`, which is generated.
-/
namespace Smb.Mach
open Smb.Plan CPU

set_option linter.unusedSectionVars false
variable {δ : Type} [Device δ]

def MSim {α : Type} (m₁ : StateM (Plan.Mach δ) α) (m₂ : StateM Plain α) : Prop :=
  (∀ u, (m₂.run u).2.bad = false → u.bad = false) ∧
  ∀ t : Plan.Mach δ, (m₂.run t.p).2.bad = false →
    (m₁.run t).1 = (m₂.run t.p).1 ∧ (m₁.run t).2.p = (m₂.run t.p).2 ∧ (m₁.run t).2.ctrl = t.ctrl

namespace MSim

theorem run_bind {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem pure {α : Type} (a : α) : MSim (δ := δ) (Pure.pure a) (Pure.pure a) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem bind {α β : Type} {m₁ : StateM (Plan.Mach δ) α} {m₂ : StateM Plain α}
    {f₁ : α → StateM (Plan.Mach δ) β} {f₂ : α → StateM Plain β}
    (hm : MSim m₁ m₂) (hf : ∀ a, MSim (f₁ a) (f₂ a)) : MSim (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨fun u h => ?_, fun t h => ?_⟩
  · rw [run_bind] at h
    exact hm.1 u ((hf _).1 _ h)
  · rw [run_bind] at h ⊢
    obtain ⟨hv, hp, hc⟩ := hm.2 t ((hf _).1 _ h)
    rw [hv]
    rw [← hp] at h
    have := (hf _).2 _ h
    rw [hp, hc] at this
    exact this

theorem ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : StateM (Plan.Mach δ) α} {a₂ b₂ : StateM Plain α}
    (ha : c → MSim a₁ a₂) (hb : ¬c → MSim b₁ b₂) : MSim (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem getRegs : MSim (getRegs (σ := Plan.Mach δ)) (getRegs (σ := Plain)) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem modRegs (f : Regs → Regs) : MSim (modRegs (σ := Plan.Mach δ) f) (modRegs (σ := Plain) f) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem ne_4015_of_readable {a : UInt16} (h : (a < 0x2000 ∨ 0x8000 ≤ a)) : (a == 0x4015) = false := by
  have : a ≠ 0x4015 := by rcases h with h | h <;> intro e <;> subst e <;> revert h <;> decide
  simpa using this

theorem rd (a : UInt16) : MSim (rd (σ := Plan.Mach δ) a) (rd (σ := Plain) a) := by
  refine ⟨fun u h => ?_, fun t h => ?_⟩
  · change (u.bad || !Plain.readable a) = false at h
    simp only [Bool.or_eq_false_iff] at h
    exact h.1
  · change (Plan.Mach.read t a).1 = (Plain.read t.p a).1 ∧ (Plan.Mach.read t a).2.p = (Plain.read t.p a).2 ∧
      (Plan.Mach.read t a).2.ctrl = t.ctrl
    change (t.p.bad || !Plain.readable a) = false at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hr : (a < 0x2000 ∨ 0x8000 ≤ a) := by
      simpa [Plain.readable] using h.2
    simp only [Plan.Mach.read, Plain.read, h.2, Bool.cond_true, ne_4015_of_readable hr, h.1, Bool.or_false, Bool.not_true]
    first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨trivial, trivial, rfl⟩ | (refine ⟨trivial, trivial, rfl⟩) | trivial

theorem wr (a : UInt16) (b : UInt8) : MSim (wr (σ := Plan.Mach δ) a b) (wr (σ := Plain) a b) := by
  refine ⟨fun u h => ?_, fun t h => ?_⟩
  · change (u.bad || !Plain.inRam a) = false at h
    simp only [Bool.or_eq_false_iff] at h
    exact h.1
  · change () = () ∧ (Plan.Mach.write t a b).p = Plain.write t.p a b ∧ (Plan.Mach.write t a b).ctrl = t.ctrl
    change (t.p.bad || !Plain.inRam a) = false at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have ha : a < 0x2000 := by simpa [Plain.inRam] using h.2
    have h1 : (a == 0x4015) = false := ne_4015_of_readable (Or.inl ha)
    have h2 : (a == 0x4014) = false := by
      have : a ≠ 0x4014 := by intro e; subst e; revert ha; decide
      simpa using this
    have hc : Plan.Mach.isCtrl a = false := by
      simp only [Plan.Mach.isCtrl, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; left; revert ha; bv_decide
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Plan.Mach.write, Plain.write, h1, h2, h.1, h.2, Bool.false_and, Bool.or_false, Bool.not_true]
    · simp only [Plan.Mach.write, hc, cond_false]

theorem idle : MSim (idle (σ := Plan.Mach δ)) (idle (σ := Plain)) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem unsupported : MSim (unsupported (σ := Plan.Mach δ)) (unsupported (σ := Plain)) := by
  refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> (change true = false at h; exact absurd h (by decide))

theorem nmiPending : MSim (nmiPending (σ := Plan.Mach δ)) (nmiPending (σ := Plain)) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem nmiPolled : MSim (nmiPolled (σ := Plan.Mach δ)) (nmiPolled (σ := Plain)) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem clearNmiPending : MSim (clearNmiPending (σ := Plan.Mach δ)) (clearNmiPending (σ := Plain)) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem setNmiPolled (b : Bool) : MSim (setNmiPolled (σ := Plan.Mach δ) b) (setNmiPolled (σ := Plain) b) :=
  ⟨fun _ h => h, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The CPU definitions above the bus primitives. -/
syntax "msim_unfold" : tactic
macro_rules
  | `(tactic| msim_unfold) => `(tactic|
      simp (config := {decide := true}) only [CPU.exec, CPU.setNZ, CPU.flag, CPU.setA, CPU.setX,
        CPU.setY, CPU.fetch, CPU.fetch16, CPU.dummyPc, CPU.dummyStack, CPU.dummyRdIf, CPU.push, CPU.pull, CPU.aZp,
        CPU.aZpX, CPU.aZpY, CPU.aAbs, CPU.aAbsI, CPU.aAbsX, CPU.aAbsY, CPU.aIndX, CPU.aIndY, CPU.adc,
        CPU.cmp, CPU.branch, CPU.shiftOp, CPU.rmw, CPU.interrupt, CPU.nmi, CPU.ld, CPU.st,
        CPU.aluOperand, CPU.isAlu, CPU.alu, ↓reduceIte])

/-- Match both programs step by step with the lemmas above, at reducible transparency. -/
syntax "msim_tac" : tactic
macro_rules
  | `(tactic| msim_tac) => `(tactic| (
      msim_unfold
      repeat' (first
        | with_reducible exact MSim.getRegs | with_reducible exact MSim.modRegs _
        | with_reducible exact MSim.rd _ | with_reducible exact MSim.wr _ _
        | with_reducible exact MSim.idle | with_reducible exact MSim.unsupported
        | with_reducible exact MSim.clearNmiPending | with_reducible exact MSim.pure _
        | with_reducible exact MSim.setNmiPolled _
        | with_reducible exact MSim.nmiPolled | with_reducible exact MSim.nmiPending
        | with_reducible refine MSim.bind ?_ (fun _ => ?_)
        | with_reducible refine MSim.ite (fun _ => ?_) (fun _ => ?_)
        | split
        | dsimp only
        | simp only [Bool.or_self, Bool.false_or, Bool.or_false])))

end MSim
end Smb.Mach

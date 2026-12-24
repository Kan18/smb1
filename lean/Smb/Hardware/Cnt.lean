import Smb.Hardware.HomRun
import Smb.Hardware.Tape

/-!
# Counting bus cycles

`Cnt σ` is a machine `σ` with a counter of its bus cycles (reads, writes, idles). Its
projection to `σ` is a bus homomorphism (`hom`), so a program run on `Cnt σ` is the same
program on `σ`, with the count alongside.

`Smb.Hardware.CntExec*` (generated) bound the count of every opcode, for every machine:
`CPU.exec op` does 1 to 7 bus cycles. `CPU.nmi` does exactly 7 (`nmi`).
-/
namespace Smb.Hardware
open Smb

structure Cnt (σ : Type) where
  s : σ
  n : Nat

namespace Cnt
variable {σ : Type} [Bus σ]

instance : Bus (Cnt σ) where
  regs x := Bus.regs x.s
  setRegs x r := ⟨Bus.setRegs x.s r, x.n⟩
  read x a := ((Bus.read x.s a).1, ⟨(Bus.read x.s a).2, x.n + 1⟩)
  write x a b := ⟨Bus.write x.s a b, x.n + 1⟩
  idle x := ⟨Bus.idle x.s, x.n + 1⟩
  unsupported x := ⟨Bus.unsupported x.s, x.n⟩
  nmiPending x := Bus.nmiPending x.s
  clearNmiPending x := ⟨Bus.clearNmiPending x.s, x.n⟩
  nmiPolled x := Bus.nmiPolled x.s
  setNmiPolled x b := ⟨Bus.setNmiPolled x.s b, x.n⟩

theorem hom : Hom.IsHom (Cnt.s (σ := σ)) where
  regs _ := rfl
  setRegs _ _ := rfl
  read _ _ := rfl
  write _ _ _ := rfl
  idle _ := rfl
  unsupported _ := rfl
  nmiPending _ := rfl
  clearNmiPending _ := rfl
  nmiPolled _ := rfl
  setNmiPolled _ _ := rfl

end Cnt

namespace Cnt
variable {σ : Type} [Bus σ]

/-- `m` does between `lo` and `hi` bus cycles, from any state. -/
structure Cost {α : Type} (m : StateM (Cnt σ) α) (lo hi : Nat) : Prop where
  h : ∀ x, x.n + lo ≤ (m.run x).2.n ∧ (m.run x).2.n ≤ x.n + hi

namespace Cost

theorem run_bind {ρ α β : Type} (x : StateM ρ α) (f : α → StateM ρ β) (s : ρ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem bind {α β : Type} {m : StateM (Cnt σ) α} {f : α → StateM (Cnt σ) β} {l₁ h₁ l₂ h₂ : Nat}
    (hm : Cost m l₁ h₁) (hf : ∀ a, Cost (f a) l₂ h₂) : Cost (m >>= f) (l₁ + l₂) (h₁ + h₂) := by
  constructor
  intro x
  rw [run_bind]
  have a := hm.h x
  have b := (hf (m.run x).1).h (m.run x).2
  omega

theorem ite {α : Type} {c : Prop} [Decidable c] {a b : StateM (Cnt σ) α} {l₁ h₁ l₂ h₂ : Nat}
    (ha : Cost a l₁ h₁) (hb : Cost b l₂ h₂) : Cost (if c then a else b) (min l₁ l₂) (max h₁ h₂) := by
  constructor
  intro x
  by_cases h : c
  · simp only [h, ↓reduceIte]; have := ha.h x; omega
  · simp only [h, ↓reduceIte]; have := hb.h x; omega

theorem mono {α : Type} {m : StateM (Cnt σ) α} {l h l' h' : Nat} (hm : Cost m l h) (hl : l' ≤ l)
    (hh : h ≤ h') : Cost m l' h' := ⟨fun x => by have := hm.h x; omega⟩

theorem zero {α : Type} {m : StateM (Cnt σ) α} (h : ∀ x, (m.run x).2.n = x.n) : Cost m 0 0 := ⟨fun x => by
  rw [h x]; omega⟩

theorem one {α : Type} {m : StateM (Cnt σ) α} (h : ∀ x, (m.run x).2.n = x.n + 1) : Cost m 1 1 := ⟨fun x => by
  rw [h x]; omega⟩

theorem pure {α : Type} (a : α) : Cost (Pure.pure a : StateM (Cnt σ) α) 0 0 := zero fun _ => rfl
theorem getRegs : Cost (CPU.getRegs (σ := Cnt σ)) 0 0 := zero fun _ => rfl
theorem modRegs (f : Regs → Regs) : Cost (CPU.modRegs (σ := Cnt σ) f) 0 0 := zero fun _ => rfl
theorem rd (a : UInt16) : Cost (CPU.rd (σ := Cnt σ) a) 1 1 := one fun _ => rfl
theorem wr (a : UInt16) (b : UInt8) : Cost (CPU.wr (σ := Cnt σ) a b) 1 1 := one fun _ => rfl
theorem idle : Cost (CPU.idle (σ := Cnt σ)) 1 1 := one fun _ => rfl
theorem unsupported : Cost (CPU.unsupported (σ := Cnt σ)) 0 0 := zero fun _ => rfl
theorem nmiPending : Cost (CPU.nmiPending (σ := Cnt σ)) 0 0 := zero fun _ => rfl
theorem clearNmiPending : Cost (CPU.clearNmiPending (σ := Cnt σ)) 0 0 := zero fun _ => rfl
theorem nmiPolled : Cost (CPU.nmiPolled (σ := Cnt σ)) 0 0 := zero fun _ => rfl
theorem setNmiPolled (b : Bool) : Cost (CPU.setNmiPolled (σ := Cnt σ) b) 0 0 := zero fun _ => rfl

end Cost
end Cnt

/-- Unfold a program on `Cnt σ` to bus primitives and bound its cycles. The bounds are
metavariables, assigned by the primitives; the branches of a `match` must cost the same. -/
syntax "cost_tac" : tactic
macro_rules
  | `(tactic| cost_tac) => `(tactic| (
      try tsim_unfold
      repeat' (first
        | with_reducible apply Cnt.Cost.getRegs | with_reducible apply Cnt.Cost.modRegs
        | with_reducible apply Cnt.Cost.rd | with_reducible apply Cnt.Cost.wr
        | with_reducible apply Cnt.Cost.idle | with_reducible apply Cnt.Cost.unsupported
        | with_reducible apply Cnt.Cost.pure
        | with_reducible apply Cnt.Cost.setNmiPolled
        | with_reducible apply Cnt.Cost.clearNmiPending
        | with_reducible apply Cnt.Cost.nmiPending
        | with_reducible apply Cnt.Cost.nmiPolled
        | with_reducible apply Cnt.Cost.bind
        | intro _
        | with_reducible apply Cnt.Cost.ite
        | (split <;> try (exfalso; simp (config := {decide := true}) at *; done))
        | dsimp only)))

end Smb.Hardware

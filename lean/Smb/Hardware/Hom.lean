import Smb.Cpu

/-!
# Bus homomorphisms

`IsHom π` says the map `π : σ → τ` between two machines commutes with every bus primitive.
Then it commutes with every opcode (`Smb.Hardware.HomExec*`, one generated theorem per opcode,
proved once for all such maps) and with `CPU.step`.

Used for wrappers that add bookkeeping to a machine without changing it: a wrapper's bus
operations act on the wrapped machine exactly, so its projection is a homomorphism.
-/
namespace Smb.Hardware.Hom
set_option linter.unusedSectionVars false

variable {σ τ : Type} [Bus σ] [Bus τ]

/-- `π` commutes with every bus primitive. -/
structure IsHom (π : σ → τ) : Prop where
  regs : ∀ s, Bus.regs (π s) = Bus.regs s
  setRegs : ∀ s r, π (Bus.setRegs s r) = Bus.setRegs (π s) r
  read : ∀ s a, Bus.read (π s) a = ((Bus.read s a).1, π (Bus.read s a).2)
  write : ∀ s a b, π (Bus.write s a b) = Bus.write (π s) a b
  idle : ∀ s, π (Bus.idle s) = Bus.idle (π s)
  unsupported : ∀ s, π (Bus.unsupported s) = Bus.unsupported (π s)
  nmiPending : ∀ s, Bus.nmiPending (π s) = Bus.nmiPending s
  clearNmiPending : ∀ s, π (Bus.clearNmiPending s) = Bus.clearNmiPending (π s)
  nmiPolled : ∀ s, Bus.nmiPolled (π s) = Bus.nmiPolled s
  setNmiPolled : ∀ s b, π (Bus.setNmiPolled s b) = Bus.setNmiPolled (π s) b

/-- The program `m₂` on `τ` does what `m₁` does on `σ`, seen through `π`. -/
def Comm {α : Type} (π : σ → τ) (m₁ : StateM σ α) (m₂ : StateM τ α) : Prop :=
  ∀ s, m₂.run (π s) = ((m₁.run s).1, π (m₁.run s).2)

namespace Comm

variable {π : σ → τ}

theorem run_bind {ρ α β : Type} (x : StateM ρ α) (f : α → StateM ρ β) (s : ρ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem pure {α : Type} (a : α) : Comm π (Pure.pure a : StateM σ α) (Pure.pure a) := fun _ => rfl

theorem bind {α β : Type} {m₁ : StateM σ α} {m₂ : StateM τ α}
    {f₁ : α → StateM σ β} {f₂ : α → StateM τ β}
    (hm : Comm π m₁ m₂) (hf : ∀ a, Comm π (f₁ a) (f₂ a)) : Comm π (m₁ >>= f₁) (m₂ >>= f₂) := by
  intro s
  rw [run_bind, run_bind, hm s]
  exact hf _ _

theorem ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : StateM σ α} {a₂ b₂ : StateM τ α}
    (ha : c → Comm π a₁ a₂) (hb : ¬c → Comm π b₁ b₂) :
    Comm π (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

open CPU

variable (h : IsHom π)
include h

theorem getRegs : Comm π (getRegs (σ := σ)) (getRegs (σ := τ)) := fun s => by
  show (Bus.regs (π s), π s) = (Bus.regs s, π s)
  rw [h.regs]

theorem modRegs (f : Regs → Regs) : Comm π (modRegs (σ := σ) f) (modRegs (σ := τ) f) := fun s => by
  show ((), Bus.setRegs (π s) (f (Bus.regs (π s)))) = ((), π (Bus.setRegs s (f (Bus.regs s))))
  rw [h.regs, h.setRegs]

theorem rd (a : UInt16) : Comm π (rd (σ := σ) a) (rd (σ := τ) a) := fun s => h.read s a

theorem wr (a : UInt16) (b : UInt8) : Comm π (wr (σ := σ) a b) (wr (σ := τ) a b) := fun s => by
  show ((), Bus.write (π s) a b) = ((), π (Bus.write s a b))
  rw [h.write]

theorem idle : Comm π (idle (σ := σ)) (idle (σ := τ)) := fun s => by
  show ((), Bus.idle (π s)) = ((), π (Bus.idle s))
  rw [h.idle]

theorem unsupported : Comm π (unsupported (σ := σ)) (unsupported (σ := τ)) := fun s => by
  show ((), Bus.unsupported (π s)) = ((), π (Bus.unsupported s))
  rw [h.unsupported]

theorem nmiPending : Comm π (nmiPending (σ := σ)) (nmiPending (σ := τ)) := fun s => by
  show (Bus.nmiPending (π s), π s) = (Bus.nmiPending s, π s)
  rw [h.nmiPending]

theorem clearNmiPending : Comm π (clearNmiPending (σ := σ)) (clearNmiPending (σ := τ)) := fun s => by
  show ((), Bus.clearNmiPending (π s)) = ((), π (Bus.clearNmiPending s))
  rw [h.clearNmiPending]

theorem nmiPolled : Comm π (nmiPolled (σ := σ)) (nmiPolled (σ := τ)) := fun s => by
  show (Bus.nmiPolled (π s), π s) = (Bus.nmiPolled s, π s)
  rw [h.nmiPolled]

theorem setNmiPolled (b : Bool) : Comm π (setNmiPolled (σ := σ) b) (setNmiPolled (σ := τ) b) := fun s => by
  show ((), Bus.setNmiPolled (π s) b) = ((), π (Bus.setNmiPolled s b))
  rw [h.setNmiPolled]

end Comm

/-- The CPU definitions above the bus primitives (as in `Smb.Refine`). -/
syntax "hom_unfold" : tactic
macro_rules
  | `(tactic| hom_unfold) => `(tactic|
      simp (config := {decide := true}) only [CPU.exec, CPU.setNZ, CPU.flag, CPU.setA, CPU.setX,
        CPU.setY, CPU.fetch, CPU.fetch16, CPU.dummyPc, CPU.dummyStack, CPU.dummyRdIf, CPU.push, CPU.pull, CPU.aZp,
        CPU.aZpX, CPU.aZpY, CPU.aAbs, CPU.aAbsI, CPU.aAbsX, CPU.aAbsY, CPU.aIndX, CPU.aIndY, CPU.adc,
        CPU.cmp, CPU.branch, CPU.shiftOp, CPU.rmw, CPU.interrupt, CPU.nmi, CPU.ld, CPU.st,
        CPU.aluOperand, CPU.isAlu, CPU.alu, ↓reduceIte])

/-- Match both programs primitive by primitive. Needs `h : IsHom π` in context. -/
syntax "hom_tac" ident : tactic
macro_rules
  | `(tactic| hom_tac $h) => `(tactic| (
      hom_unfold
      repeat' (first
        | with_reducible exact Comm.getRegs $h | with_reducible exact Comm.modRegs $h _
        | with_reducible exact Comm.rd $h _ | with_reducible exact Comm.wr $h _ _
        | with_reducible exact Comm.idle $h | with_reducible exact Comm.unsupported $h
        | with_reducible exact Comm.nmiPending $h | with_reducible exact Comm.clearNmiPending $h
        | with_reducible exact Comm.nmiPolled $h | with_reducible exact Comm.setNmiPolled $h _
        | with_reducible exact Comm.pure _
        | with_reducible refine Comm.bind ?_ (fun _ => ?_)
        | with_reducible refine Comm.ite (fun _ => ?_) (fun _ => ?_)
        | split
        | dsimp only)))

end Smb.Hardware.Hom

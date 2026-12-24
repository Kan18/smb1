import Smb.Hardware.NesNmi
import Smb.Hardware.Tape

/-!
# One instruction in the handler's body, per opcode

`A h P`: the invariant, NMIs off, nothing pending, nothing polled, hijack flag `h`,
`dead = 0`, ROM `P`.
`B h P`: nothing polled, anything pending has NMIs on, and the rest of `A`.
`Run m Pre Post`: from any state in `Pre`, `m` ends in `Post`.

`body_tac` proves `Run (CPU.exec op) (A h P) (B h P)` primitive by primitive: every read, idle
cycle and write that is provably not to PPU register 0 keeps `A`; any other write moves to `B`,
after which only register operations may follow. It fails exactly for the opcodes whose
non-final write may hit register 0: the absolute read-modify-writes.
-/
namespace Smb.Hardware.BodyRun
open Smb

def A (h : Bool) (P : ByteArray) (o : Obs) : Prop :=
  Ppu.PpuOk o.w.nes ∧ NesNmi.Q o.w.nes ∧ o.hij = h ∧ o.w.nes.dead = 0 ∧ o.w.nes.prg = P

def B (h : Bool) (P : ByteArray) (o : Obs) : Prop :=
  Ppu.PpuOk o.w.nes ∧ o.w.nes.nmiPolled = false ∧ (o.w.nes.nmiPending = true → o.w.nes.ctrl &&& 0x80 ≠ 0) ∧
  o.hij = h ∧ o.w.nes.dead = 0 ∧ o.w.nes.prg = P

structure Run {α : Type} (m : StateM Obs α) (Pre Post : Obs → Prop) : Prop where
  h : ∀ x, Pre x → Post (m.run x).2

theorem ab {h : Bool} {P : ByteArray} {o : Obs} (x : A h P o) : B h P o := by
  obtain ⟨ok, ⟨_, q2, q3⟩, rest⟩ := x
  have e2 : o.w.nes.nmiPending = false := q2
  refine ⟨ok, q3, fun hp => ?_, rest⟩
  rw [e2] at hp; cases hp

theorem ite_bind {α β : Type} {c : Prop} [Decidable c] (a b : StateM Obs α) (f : α → StateM Obs β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

namespace Run
variable {h : Bool} {P : ByteArray}

theorem bind {α β : Type} {m : StateM Obs α} {f : α → StateM Obs β} {Pre Mid Post : Obs → Prop}
    (hm : Run m Pre Mid) (hf : ∀ a, Run (f a) Mid Post) : Run (m >>= f) Pre Post :=
  ⟨fun x hx => (hf (m.run x).1).h _ (hm.h x hx)⟩

theorem ite {α : Type} {c : Prop} [Decidable c] {a b : StateM Obs α} {Pre Post : Obs → Prop}
    (ha : Run a Pre Post) (hb : Run b Pre Post) : Run (if c then a else b) Pre Post := by
  split
  · exact ha
  · exact hb

theorem weak {α : Type} {m : StateM Obs α} (hm : Run m (A h P) (A h P)) : Run m (A h P) (B h P) :=
  ⟨fun x hx => ab (hm.h x hx)⟩

theorem pure {α : Type} {Pre : Obs → Prop} (a : α) : Run (Pure.pure a : StateM Obs α) Pre Pre := ⟨fun _ hx => hx⟩
theorem getRegs {Pre : Obs → Prop} : Run (CPU.getRegs (σ := Obs)) Pre Pre := ⟨fun _ hx => hx⟩

theorem modRegsA (f : Regs → Regs) : Run (CPU.modRegs (σ := Obs) f) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨⟨o1, o2⟩, _⟩ := Ppu.all_holds.free n (f (Bus.regs n)) false 0 ok
  have q' : NesNmi.Q (Bus.setRegs n (f (Bus.regs n))) := by unfold NesNmi.Q at q ⊢; rw [o2]; exact q
  exact ⟨o1, q', h1, h2, h3⟩

theorem modRegsB (f : Regs → Regs) : Run (CPU.modRegs (σ := Obs) f) (B h P) (B h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, p1, p2, h1, h2, h3⟩ => ?_⟩
  obtain ⟨⟨o1, _⟩, _⟩ := Ppu.all_holds.free n (f (Bus.regs n)) false 0 ok
  exact ⟨o1, p1, p2, h1, h2, h3⟩

theorem unsupportedA : Run (CPU.unsupported (σ := Obs)) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, ⟨o1, o2⟩, _⟩ := Ppu.all_holds.free n (Bus.regs n) false 0 ok
  have q' : NesNmi.Q (Bus.unsupported n) := by unfold NesNmi.Q at q ⊢; rw [o2]; exact q
  exact ⟨o1, q', h1, h2, h3⟩

theorem unsupportedB : Run (CPU.unsupported (σ := Obs)) (B h P) (B h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, p1, p2, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, ⟨o1, _⟩, _⟩ := Ppu.all_holds.free n (Bus.regs n) false 0 ok
  exact ⟨o1, p1, p2, h1, h2, h3⟩

theorem rdA (a : UInt16) : Run (CPU.rd (σ := Obs) a) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, r2, _, _, _, r6, _⟩ := Keep.rdS_f n a
  have ok' : Ppu.PpuOk (NES.rdS n a).2 := by
    cases hd : n.dmaPending
    · exact (Ppu.all_holds.read n a ok hd).1
    · exact (Ppu.all_holds.readDma n a ok hd).1
  exact ⟨ok', NesNmi.rdS_Q n a ok q, h1, r6 h2, by show (NES.rdS n a).2.prg = P; rw [r2]; exact h3⟩

theorem idleA : Run (CPU.idle (σ := Obs)) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  have k := Keep.tickS_f n
  exact ⟨(Ppu.all_holds.tick n ok).1, NesNmi.tickS_Q n ok q, h1, k.2 h2,
    by show (NES.tickS n).prg = P; rw [(Keep.kp_f k.1).2.1]; exact h3⟩

theorem wrA (a : UInt16) (b : UInt8) (hc : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0)) :
    Run (CPU.wr (σ := Obs) a b) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, w2, _, _, _, w6⟩ := Keep.wrS_f n a b h2
  exact ⟨(Ppu.all_holds.write n a b ok).1, NesNmi.wrS_Q n a b ok hc q, h1, w6,
    by show (NES.wrS n a b).prg = P; rw [w2]; exact h3⟩

theorem wrAB (a : UInt16) (b : UInt8) : Run (CPU.wr (σ := Obs) a b) (A h P) (B h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, w2, _, _, _, w6⟩ := Keep.wrS_f n a b h2
  obtain ⟨p1, p2⟩ := NesNmi.wrS_ctrl n a b ok q
  exact ⟨(Ppu.all_holds.write n a b ok).1, p1, p2, h1, w6, by show (NES.wrS n a b).prg = P; rw [w2]; exact h3⟩

theorem clearA : Run (CPU.clearNmiPending (σ := Obs)) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, _, ⟨o1, o2⟩, _⟩ := Ppu.all_holds.free n (Bus.regs n) false 0 ok
  have qp : n.nmiPending = false := q.2.1
  have q' : NesNmi.Q (Bus.clearNmiPending n) := by unfold NesNmi.Q at q ⊢; rw [o2]; exact ⟨q.1, rfl, q.2.2⟩
  refine ⟨o1, q', ?_, h2, h3⟩
  · show (hij || n.nmiPending) = h
    rw [qp, Bool.or_false]; exact h1

theorem setPolledA : Run (CPU.setNmiPolled (σ := Obs) false) (A h P) (A h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, q, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, _, _, ⟨o1, o2⟩, _⟩ := Ppu.all_holds.free n (Bus.regs n) false 0 ok
  have q' : NesNmi.Q (Bus.setNmiPolled n false) := by unfold NesNmi.Q at q ⊢; rw [o2]; exact ⟨q.1, q.2.1, rfl⟩
  exact ⟨o1, q', h1, h2, h3⟩

theorem polledA {β : Type} {f : Bool → StateM Obs β} {Post : Obs → Prop} (hf : Run (f false) (A h P) Post) :
    Run (CPU.nmiPolled >>= f) (A h P) Post :=
  ⟨fun x hx => by
    have e : (CPU.nmiPolled >>= f).run x = (f x.w.nes.nmiPolled).run x := rfl
    have : x.w.nes.nmiPolled = false := hx.2.1.2.2
    rw [e, this]; exact hf.h x hx⟩

theorem polledB {β : Type} {f : Bool → StateM Obs β} {Post : Obs → Prop} (hf : Run (f false) (B h P) Post) :
    Run (CPU.nmiPolled >>= f) (B h P) Post :=
  ⟨fun x hx => by
    have e : (CPU.nmiPolled >>= f).run x = (f x.w.nes.nmiPolled).run x := rfl
    rw [e, hx.2.1]; exact hf.h x hx⟩

theorem pendingA {β : Type} {f : Bool → StateM Obs β} {Post : Obs → Prop} (hf : Run (f false) (A h P) Post) :
    Run (CPU.nmiPending >>= f) (A h P) Post :=
  ⟨fun x hx => by
    have e : (CPU.nmiPending >>= f).run x = (f x.w.nes.nmiPending).run x := rfl
    have : x.w.nes.nmiPending = false := hx.2.1.2.1
    rw [e, this]; exact hf.h x hx⟩

end Run

syntax "body_norm" : tactic
macro_rules
  | `(tactic| body_norm) => `(tactic|
      simp (config := {decide := true}) only [CPU.exec, CPU.setNZ, CPU.flag, CPU.setA, CPU.setX,
        CPU.setY, CPU.fetch, CPU.fetch16, CPU.dummyPc, CPU.dummyStack, CPU.dummyRdIf, CPU.push, CPU.pull, CPU.aZp,
        CPU.aZpX, CPU.aZpY, CPU.aAbs, CPU.aAbsI, CPU.aAbsX, CPU.aAbsY, CPU.aIndX, CPU.aIndY, CPU.adc,
        CPU.cmp, CPU.branch, CPU.shiftOp, CPU.rmw, CPU.interrupt, CPU.nmi, CPU.ld, CPU.st,
        CPU.aluOperand, CPU.isAlu, CPU.alu, ↓reduceIte, bind_assoc, pure_bind, ite_bind])

/-- Stage `A` to stage `B`, primitive by primitive (see the module header). -/
syntax "body_tac" : tactic
macro_rules
  | `(tactic| body_tac) => `(tactic| (
      try body_norm
      repeat' (first
        | with_reducible apply Run.pure
        | with_reducible apply Run.getRegs
        | with_reducible apply Run.weak (Run.modRegsA _) | with_reducible apply Run.modRegsB
        | with_reducible apply Run.weak (Run.rdA _) | with_reducible apply Run.weak Run.idleA
        | with_reducible apply Run.wrAB
        | with_reducible apply Run.weak Run.unsupportedA | with_reducible apply Run.unsupportedB
        | with_reducible apply Run.weak Run.clearA | with_reducible apply Run.weak Run.setPolledA
        | with_reducible apply Run.weak (Run.pure _) | with_reducible apply Run.weak Run.getRegs
        | with_reducible apply Run.bind (Run.modRegsA _) | with_reducible apply Run.bind (Run.modRegsB _)
        | with_reducible apply Run.bind Run.getRegs
        | with_reducible apply Run.bind (Run.rdA _) | with_reducible apply Run.bind Run.idleA
        | with_reducible apply Run.bind Run.unsupportedA | with_reducible apply Run.bind Run.unsupportedB
        | with_reducible apply Run.bind Run.clearA | with_reducible apply Run.bind Run.setPolledA
        | with_reducible apply Run.bind (Run.wrA _ _ (by bv_decide (config := { enums := false })))
        | with_reducible apply Run.bind (Run.wrAB _ _)
        | with_reducible apply Run.polledA | with_reducible apply Run.polledB
        | with_reducible apply Run.pendingA
        | with_reducible apply Run.ite
        | intro _
        | (split <;> try (exfalso; simp (config := {decide := true}) at *; done))
        | (simp only [bind_assoc, pure_bind, ite_bind, Bool.or_false, Bool.false_or])
        | dsimp only)))

end Smb.Hardware.BodyRun

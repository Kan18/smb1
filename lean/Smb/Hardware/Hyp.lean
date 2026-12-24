import Smb.Hardware.Bridge
import Smb.Hardware.RegPc
import Smb.Boot.Start

/-!
# The NES facts the proof of `Hardware` assumes

Each hypothesis below is a statement about `Nes.lean` (and the fixed code at the handler's
prologue and tail, which is part of the NES state's ROM). None mentions the game model. They are
checked instruction by instruction on the C emulator (0 failures on the
movie and on random runs), and all are proved in this folder: `Smb.Hardware.hardware` has no hypothesis.

States are quantified over `Reach`: every NES state the frame loop can produce from power-on,
for any controller bytes.

Notation: `fp s` is the frame position in dots, `c7 s` is bit 7 of PPU register 0. For an
observed state `o`, `stepQ o` is the instruction without the final NMI check
(`TapeSim.stepQ`), and `CPU.step` is `stepQ` followed by the NMI sequence when the poll asks
for it (`TapeSim.obs_step_split`).

Phases of a handler run: the prologue (`ProOk i`), the body (`BodyOk`),
and from the tail's `lda $2002` on, the wait (`WaitF p`: `pla`, `ora`, `sta $2000`, `rti`, then
the idle loop).
-/
namespace Smb.Hardware
open Smb Smb.Plan Smb.Goal

/-- Frame position in dots. -/
def fp (s : NES) : Nat := s.fpos.toNat

/-- NMIs enabled in PPU register 0. -/
def c7 (s : NES) : Bool := s.ctrl &&& 0x80 != 0

/-- States the frame loop reaches from power-on, for any controller bytes. -/
inductive Reach : NES → Prop
  | init : Reach initial
  | step (s : NES) : Reach s → s.frameDone = false → Reach (CPU.step.run s).2
  | start (s : NES) (b : UInt8) : Reach s → Reach (startFrame b s)

/-- A byte of RAM or ROM as the CPU reads it (as `Mach`'s `Plain.memRead`). -/
def memN (s : NES) (a : UInt16) : UInt8 :=
  if a < 0x2000 then s.ram.get! (a &&& 0x7FF).toNat else s.prg.get! (a &&& 0x7FFF).toNat

/-- `RmwCtrl` (Reg clause 3) on the NES. -/
def RmwCtrlN (s : NES) : Prop :=
  let op := memN s s.pc
  let base := (memN s (s.pc + 1)).toUInt16 ||| ((memN s (s.pc + 2)).toUInt16 <<< 8)
  (rmwAbs op = true ∧ Mach.isCtrl base = true) ∨
  (rmwAbsX op = true ∧ Mach.isCtrl (base + s.x.toUInt16) = true)

/-! ## Phases -/

/-- The prologue's instruction addresses: `lda $0778; and #$7F; sta $0778; and #$7E; sta $2000`. -/
def proPC : Nat → UInt16
  | 0 => 0x8082 | 1 => 0x8085 | 2 => 0x8087 | 3 => 0x808A | _ => 0x808C

/-- Before prologue instruction `i`. The NMI line is high and recorded, nothing is pending, and
the frame position is early in vblank. `ProOk 0` is what an entry looks like. Before the last
store, the accumulator has bit 7 clear. -/
def ProOk (i : Nat) (s : NES) : Prop :=
  s.pc = proPC i ∧ s.vbl = true ∧ s.nmiLine = true ∧ c7 s = true ∧ s.nmiPending = false ∧
  s.nmiPolled = false ∧ 342 ≤ fp s ∧ fp s ≤ 2500 + 12 * i ∧ s.dmaPending = false ∧ s.dead = 0 ∧
  s.prg = prg ∧ s.frameDone = false ∧ (i = 4 → s.a &&& 0x80 = 0)

/-- Inside the body of a run: NMIs disabled, none pending, none polled. -/
def BodyOk (s : NES) : Prop :=
  c7 s = false ∧ s.nmiPending = false ∧ s.dead = 0 ∧ s.prg = prg ∧ s.nmiPolled = false

/-- The wait's instruction addresses: `pla`, `ora #$80`, `sta $2000`, `rti`, the idle loop. -/
def waitPC : Nat → UInt16
  | 0 => 0x817B | 1 => 0x817C | 2 => 0x817E | 3 => 0x8181 | _ => idlePC

/-- The wait phase `p` (0 `pla` … 3 `rti`, 4 the idle loop), PC aside. Before the store nothing
can be pending; after it, a high line is either already pending or not yet recorded; anything
pending has `vbl` set; and `vbl` is only ever seen early in a frame. Nothing is polled, the line
is high exactly when something is pending, a `vbl` not yet pending rose at most 12 dots an
instruction after position 2000 (before the store) or just now (after it), and the store's
value has bit 7 set. -/
def WaitF (p : Nat) (s : NES) : Prop :=
  s.dmaPending = false ∧ s.dead = 0 ∧ s.prg = prg ∧
  (p < 3 → c7 s = false ∧ s.nmiPending = false ∧ s.nmiLine = false) ∧
  (3 ≤ p → c7 s = true ∧ (s.vbl = true → s.nmiPending = true ∨ s.nmiLine = false)) ∧
  (s.nmiPending = true → s.vbl = true) ∧ (s.vbl = true → fp s ≤ 2400) ∧
  s.nmiPolled = false ∧ (s.nmiLine = true → s.nmiPending = true) ∧ (s.nmiPending = true → s.nmiLine = true) ∧
  (s.vbl = true → s.nmiPending = false → fp s ≤ (if p < 3 then 2000 + 12 * p else 342)) ∧
  (p = 2 → s.a &&& 0x80 ≠ 0)

/-! ## The hypotheses -/

/-- **H-clock.** Inside a frame, every instruction (with the NMI sequence, if one is taken) lasts
2 to 8000 CPU cycles (up to two sprite DMAs) and moves the frame position by 3 dots a cycle; the frame ends (event 7) when
the position passes the frame length, 89,341 or 89,342 dots, and the position wraps. -/
def HClock : Prop := ∀ s : NES, Reach s → s.frameDone = false →
  let s' := (CPU.step.run s).2
  let D := (s'.cyc - s.cyc).toNat
  fp s < s.flen.toNat ∧ 89341 ≤ s.flen.toNat ∧ s.flen.toNat ≤ 89342 ∧ 2 ≤ D ∧ D ≤ 8000 ∧
  (s'.frameDone = false → fp s' = fp s + 3 * D) ∧
  (s'.frameDone = true → ∃ L, 89341 ≤ L ∧ L ≤ 89342 ∧ fp s' + L = fp s + 3 * D)

/-- **H-vbl.** The vblank flag rises only when the frame position passes 342 (event 0), possibly
just after a wrap. -/
def HVblUp : Prop := ∀ s : NES, Reach s → s.frameDone = false →
  s.vbl = false → (CPU.step.run s).2.vbl = true → fp s < 342 ∨ (CPU.step.run s).2.frameDone = true

/-- **H-pro.** The prologue: no NMI, no hijack, and its last store leaves NMIs off. -/
def HPro : Prop := ∀ (o : Obs) (i : Nat), i < 5 → Reach o.w.nes → ProOk i o.w.nes →
  let q := (TapeSim.stepQ.run o).2
  q.w.nes.nmiPolled = false ∧ q.hij = o.hij ∧ q.w.nes.frameDone = false ∧
  (i < 4 → ProOk (i + 1) q.w.nes) ∧ (i = 4 → BodyOk q.w.nes)

/-- **H-body.** With NMIs off and nothing pending, an instruction keeps the hijack flag (no
`BRK` finds an NMI pending) and the ROM; if it starts in ROM and is not a read-modify-write of
`$2000`, it takes no NMI, and if it leaves something pending, it turned NMIs on. (The first part
has no premise on the opcode: the proof needs it to relate the run before it knows `RegPc`.) -/
def HBody : Prop := ∀ o : Obs, Reach o.w.nes → o.w.nes.frameDone = false → BodyOk o.w.nes →
  let q := (TapeSim.stepQ.run o).2
  q.hij = o.hij ∧ q.w.nes.dead = 0 ∧ q.w.nes.prg = prg ∧
  (0x8000 ≤ o.w.nes.pc → ¬ RmwCtrlN o.w.nes → q.w.nes.nmiPolled = false ∧
    (q.w.nes.nmiPending = true → c7 q.w.nes = true))

/-- **H-read.** The tail's `lda $2002`: it starts the wait, and `vbl` can be set after it only if
the flag rose after the read (the position passed 342 during the instruction, or a wrap). -/
def HRead : Prop := ∀ o : Obs, Reach o.w.nes → o.w.nes.frameDone = false → BodyOk o.w.nes →
  o.w.nes.pc = 0x8178 →
  let q := (TapeSim.stepQ.run o).2
  q.w.nes.nmiPolled = false ∧ q.hij = o.hij ∧ WaitF 0 q.w.nes ∧ q.w.nes.pc = waitPC 0 ∧
  (q.w.nes.vbl = true → fp o.w.nes < 342 ∨ q.w.nes.frameDone = true)

/-- **H-wait.** One instruction of the wait. No NMI is taken before `rti`; without an NMI, the
next phase follows (the PC after `rti` comes from the stack, so it is not claimed). -/
def HWait : Prop := ∀ (o : Obs) (p : Nat), Reach o.w.nes → o.w.nes.frameDone = false → p ≤ 4 →
  WaitF p o.w.nes → o.w.nes.pc = waitPC p →
  let q := (TapeSim.stepQ.run o).2
  q.hij = o.hij ∧ (p < 3 → q.w.nes.nmiPolled = false) ∧
  (q.w.nes.nmiPolled = false → WaitF (min (p + 1) 4) q.w.nes ∧ (p ≠ 3 → q.w.nes.pc = waitPC (min (p + 1) 4)))

/-- **H-entry.** An NMI taken at the end of `rti` or of an idle-loop `jmp`, returning to the idle
loop, gives an entry that looks like `ProOk 0`, in the same frame. -/
def HEntry : Prop := ∀ (o : Obs) (p : Nat), Reach o.w.nes → o.w.nes.frameDone = false →
  3 ≤ p → p ≤ 4 → WaitF p o.w.nes → o.w.nes.pc = waitPC p →
  let q := (TapeSim.stepQ.run o).2
  q.w.nes.pc = idlePC → q.w.nes.nmiPolled = true → q.w.nes.frameDone = false ∧ ProOk 0 (CPU.nmi.run q).2.w.nes

/-- **H-cyc.** `Mach` on the right tape counts no more cycles for an instruction than the NES
(the NES also counts sprite-DMA stalls and the NMI sequence). -/
def HCyc : Prop := ∀ (o : Obs) (t : Mach Tape) (l suf : List UInt8), TRel o t →
  Reach o.w.nes → o.w.nes.frameDone = false → (TapeSim.stepQ.run o).2.hij = false →
  (TapeSim.stepQ.run o).2.log = o.log ++ l → t.dev.bytes = l ++ suf →
  ((TapeSim.stepQ.run t).2.p.cyc - t.p.cyc).toNat ≤ ((CPU.step.run o.w.nes).2.cyc - o.w.nes.cyc).toNat

/-- **H-boot.** The first entry of frame 32 (`Smb.Boot.Entry`) looks like `ProOk 0`, and RAM
has its 2 KB. -/
def HBoot : Prop := ∀ pre : List UInt8, pre.length = 32 → ∀ (b : UInt8) (n : Nat),
  Boot.Entry (startFrame b (NES.runFrames pre initial)) n →
  ProOk 0 (Boot.stepN n (startFrame b (NES.runFrames pre initial))) ∧
  (Boot.stepN n (startFrame b (NES.runFrames pre initial))).ram.size = 0x800

/-- All of them. -/
structure Hyps : Prop where
  clock : HClock
  vblUp : HVblUp
  pro : HPro
  body : HBody
  read : HRead
  wait : HWait
  entry : HEntry
  cyc : HCyc
  boot : HBoot

end Smb.Hardware

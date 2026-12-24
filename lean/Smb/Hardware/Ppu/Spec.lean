import Smb.Game
import Smb.Goal.OneOne

/-!
# The PPU scheduling invariant: definitions and the contract

Everything here is a definition. Each fact proved in this folder is stated as a named
`def Spec.<Name> : Prop`; the theorem proving it is `Smb.Hardware.Ppu.<name>_holds`. No fact assumes anything about `unmodelled`.

The shape: an invariant `PpuOk` on NES states, a small view
`TV` of the state, and a reference step on the view, one PPU dot (`Dot`) and one bus cycle
(`CycK`), which every primitive of the `Bus NES` instance follows under `PpuOk`.
-/
namespace Smb.Hardware.Ppu
open Smb NES

/-- Frame position in dots (as `Smb.Hardware.fp`). -/
def fp (s : NES) : Nat := s.fpos.toNat

/-- Where the phase waiting for event `e` starts: the position of the previous event. -/
def phLo (s : NES) (e : UInt8) : UInt32 :=
  match e with
  | 0 => 0
  | 1 => 342
  | 2 => 21 * 341 + 1
  | 3 => 21 * 341 + 304
  | 4 => if s.line = 0 then 21 * 341 + 339 else line0 s + (s.line - 1) * 341 + 256
  | 6 => line0 s + s.line * 341
  | 7 => line0 s + 239 * 341 + 256
  | _ => 0

/-- **The PPU scheduling invariant**, at a point where no event is due (between primitives,
and at the access inside a cycle). The event index names the next phase event; the frame
position lies in that phase; `nextEv` is the earliest of the phase event and the two pending
sprite events, both of which are ahead; the frame length is 89,341 or 89,342 with `skipped`
fixed at event 3; vblank is only set between events 0 and 1; a suppressed vblank only at dot
341. -/
structure PpuOk (s : NES) : Prop where
  idx : s.evIdx = 0 ∨ s.evIdx = 1 ∨ s.evIdx = 2 ∨ s.evIdx = 3 ∨ s.evIdx = 4 ∨ s.evIdx = 6 ∨ s.evIdx = 7
  skip : s.skipped ≤ 1
  flen : s.flen = 262 * 341 - s.skipped
  skip0 : s.evIdx ≤ 3 → s.skipped = 0
  next : s.nextEv = min (phPos s s.evIdx) (min s.hitPos s.overflowPos)
  lt : s.fpos < s.nextEv
  hit : s.fpos < s.hitPos
  ovf : s.fpos < s.overflowPos
  line240 : (s.evIdx = 0 ∨ s.evIdx = 1 ∨ s.evIdx = 2 ∨ s.evIdx = 7) → s.line = 240
  line0 : s.evIdx = 3 → s.line = 0
  lineL : (s.evIdx = 4 ∨ s.evIdx = 6) → s.line < 240
  lo : phLo s s.evIdx ≤ s.fpos
  vbl : s.vbl = true → s.evIdx = 1
  supp : s.suppressVbl = true → s.fpos = 341

/-! ## The view and its reference step -/

/-- The part of the NES state the NES-side proof follows across bus cycles. -/
structure TV where
  cyc : UInt64
  fpos : UInt32
  flen : UInt32
  frameDone : Bool
  vbl : Bool
  suppressVbl : Bool
  ctrl : UInt8
  nmiLine : Bool
  nmiPending : Bool
  nmiPolled : Bool
  dead : UInt8
  dmaPending : Bool
  dmaPage : UInt8
  deriving DecidableEq

def tv (s : NES) : TV :=
  { cyc := s.cyc, fpos := s.fpos, flen := s.flen, frameDone := s.frameDone, vbl := s.vbl,
    suppressVbl := s.suppressVbl, ctrl := s.ctrl, nmiLine := s.nmiLine, nmiPending := s.nmiPending,
    nmiPolled := s.nmiPolled, dead := s.dead, dmaPending := s.dmaPending, dmaPage := s.dmaPage }

/-- One PPU dot on the view. With `p = fpos + 1`: event 0 at 342 sets `vbl` unless suppressed;
event 1 at 7162 clears `vbl` and `dead`; event 3 at 7500 sets the frame length to 89,341 or
89,342; event 7 at `flen` ends the frame and wraps the position; at any other position nothing
else changes. The only non-determinism is the new `flen` at event 3. -/
def Dot (v v' : TV) : Prop :=
  let p := v.fpos + 1
  if p = 342 then v' = { v with fpos := p, vbl := !v.suppressVbl, suppressVbl := false }
  else if p = 21 * 341 + 1 then v' = { v with fpos := p, vbl := false, dead := 0 }
  else if p = 21 * 341 + 339 then
    v' = { v with fpos := p, flen := 89341 } ∨ v' = { v with fpos := p, flen := 89342 }
  else if p = v.flen then v' = { v with fpos := 0, frameDone := true, flen := 89342 }
  else v' = { v with fpos := p }

/-- What a bus cycle does besides its dots. -/
inductive Kind where
  | read (a : UInt16)
  | write (a : UInt16) (b : UInt8)
  | idle
  deriving DecidableEq

/-- A read of PPU status (`$2002` and its mirrors). -/
def Is2002 (a : UInt16) : Prop := 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 2

/-- The access on the view (after the cycle's first dot). -/
def acc : Kind → TV → TV
  | .read a, v =>
    if 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 2 then
      { v with vbl := false, suppressVbl := v.suppressVbl || v.fpos == 341 }
    else v
  | .write a b, v =>
    if 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0 ∧ v.dead = 0 then { v with ctrl := b }
    else if a = 0x4014 then { v with dmaPending := true, dmaPage := b }
    else v
  | .idle, v => v

/-- The NMI sample between the second and third dot. -/
def nmiSample (v : TV) : TV :=
  let line := v.vbl && v.ctrl &&& 0x80 != 0
  { v with nmiPolled := v.nmiPending, nmiPending := v.nmiPending || (line && !v.nmiLine),
           nmiLine := line }

/-- One bus cycle of kind `k` on the view: count, dot, access, dot, NMI sample, dot. -/
def CycK (k : Kind) (v v' : TV) : Prop :=
  ∃ v1 v2, Dot { v with cyc := v.cyc + 1 } v1 ∧ Dot (acc k v1) v2 ∧ Dot (nmiSample v2) v'

/-- A chain of bus cycles. -/
inductive Chain : List Kind → TV → TV → Prop
  | nil (v : TV) : Chain [] v v
  | cons {k : Kind} {l : List Kind} {v v1 v' : TV} : CycK k v v1 → Chain l v1 v' → Chain (k :: l) v v'

/-- Cycles a sprite DMA takes before the read it halted: 513, or 514 when it starts on an even
cycle count (the halt read ends on an odd count and one alignment read follows). -/
def dmaLen (s : NES) : Nat := if s.cyc.toNat % 2 = 0 then 514 else 513

/-- The cycle kinds of a sprite DMA from page `pg` halting a read of `a` (the bytes written to
`$2004` are left open), and of that read. -/
def DmaKind (a : UInt16) (pg : UInt8) (k : Kind) : Prop :=
  k = .read a ∨ (∃ i : UInt16, i < 256 ∧ k = .read ((pg.toUInt16 <<< 8) ||| i)) ∨
  (∃ b, k = .write 0x2004 b)

/-! ## The contract: facts proved about `Nes.lean` -/

namespace Spec

/-! ### The invariant -/

/-- At power-on (after reset). -/
def InitOk : Prop := PpuOk initial

/-- Bounds the invariant gives: position inside the frame, the frame length, and where
vblank can be set. -/
def Bounds : Prop := ∀ s : NES, PpuOk s →
  s.fpos < s.flen ∧ (s.flen = 89341 ∨ s.flen = 89342) ∧
  (s.vbl = true → 342 ≤ s.fpos ∧ s.fpos < 21 * 341 + 1) ∧ (s.suppressVbl = true → s.fpos = 341)

/-! ### One dot never drops an event -/

/-- `handleEv` applied `n` times. -/
def evIter : Nat → NES → NES
  | 0, t => t
  | n + 1, t => evIter n (handleEv t)

/-- `n` events were due one after another from `t`, and handling them leaves none due. -/
def EvDone (n : Nat) (t r : NES) : Prop :=
  r = evIter n t ∧ (∀ i < n, (evIter i t).nextEv ≤ (evIter i t).fpos) ∧ r.fpos < r.nextEv

/-- One dot from a state with the invariant handles at most three events (a sprite-0 hit, a
sprite overflow, a phase event) and never reaches `ppuEvents.go`'s fuel-exhausted branch;
it keeps the invariant and follows `Dot` on the view. -/
def DotOk : Prop := ∀ s : NES, PpuOk s →
  (∃ n ≤ 3, EvDone n { s with fpos := s.fpos + 1 } (advancePpu s 1)) ∧
  PpuOk (advancePpu s 1) ∧ Dot (tv s) (tv (advancePpu s 1))

/-! ### Every primitive follows the reference step and keeps the invariant -/

/-- A write is one cycle. -/
def WriteOk : Prop := ∀ (s : NES) (a : UInt16) (b : UInt8), PpuOk s →
  PpuOk (wrS s a b) ∧ CycK (.write a b) (tv s) (tv (wrS s a b))

/-- An idle cycle. -/
def TickOk : Prop := ∀ s : NES, PpuOk s → PpuOk (tickS s) ∧ CycK .idle (tv s) (tv (tickS s))

/-- A read without DMA is one cycle. -/
def ReadOk : Prop := ∀ (s : NES) (a : UInt16), PpuOk s → s.dmaPending = false →
  PpuOk (rdS s a).2 ∧ CycK (.read a) (tv s) (tv (rdS s a).2)

/-- A read with a sprite DMA latched: the latch is cleared, then `dmaLen s` DMA cycles, then
the read; 514 or 515 cycles in all. -/
def ReadDmaOk : Prop := ∀ (s : NES) (a : UInt16), PpuOk s → s.dmaPending = true →
  PpuOk (rdS s a).2 ∧
  ∃ l : List Kind, l.length = dmaLen s + 1 ∧ (∀ k ∈ l, DmaKind a s.dmaPage k) ∧
    Chain l { tv s with dmaPending := false } (tv (rdS s a).2)

/-- The clock-free primitives and `startFrame`: each changes the view only in its own field
and keeps the invariant. -/
def FreeOk : Prop := ∀ (s : NES) (r : Regs) (c : Bool) (b : UInt8), PpuOk s →
  (PpuOk (Bus.setRegs s r) ∧ tv (Bus.setRegs s r) = tv s) ∧
  (PpuOk (Bus.unsupported s) ∧ tv (Bus.unsupported s) = tv s) ∧
  (PpuOk (Bus.clearNmiPending s) ∧ tv (Bus.clearNmiPending s) = { tv s with nmiPending := false }) ∧
  (PpuOk (Bus.setNmiPolled s c) ∧ tv (Bus.setNmiPolled s c) = { tv s with nmiPolled := c }) ∧
  (PpuOk (Smb.Goal.startFrame b s) ∧ tv (Smb.Goal.startFrame b s) = { tv s with frameDone := false })

/-- All of them. -/
structure All : Prop where
  init : InitOk
  bounds : Bounds
  dot : DotOk
  write : WriteOk
  tick : TickOk
  read : ReadOk
  readDma : ReadDmaOk
  free : FreeOk

end Spec
end Smb.Hardware.Ppu

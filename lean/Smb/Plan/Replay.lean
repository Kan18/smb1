import Smb.Plan.Mach
import Smb.Plan.CpuFault

/-!
# Replaying recorded runs against the definitions

Executable helpers for `Smb.Plan.Check`. They prove nothing in general. They test, on recorded
inputs, that the definitions in `Mach`, `CpuFault` and `Interface` describe what the NES model
does: where handler runs start, which of them clear memory, and that `Mach NES` stays in step
with the NES through a whole handler run.
-/
namespace Smb.Plan.Replay
open Smb.Goal

/-- What happened in one frame: how many handler runs were entered, and whether the area clear
(`InitializeMemory` at `$90CC` with `Y = $4B`) was called. -/
structure FrameLog where
  entries : Nat
  clear : Bool
deriving Repr, DecidableEq

/-- Run one frame and log it. -/
def frameLog (b : UInt8) (s : NES) : FrameLog × NES :=
  go NES.frameFuel 0 false (startFrame b s)
where
  go : Nat → Nat → Bool → NES → FrameLog × NES
    | 0, e, c, s => (⟨e, c⟩, { s with unmodelled := true })
    | n + 1, e, c, s =>
      if s.frameDone then (⟨e, c⟩, s) else
        let pc := s.pc
        let s := (CPU.step.run s).2
        let e := e + (if s.pc == 0x8082 && pc != 0x8082 then 1 else 0)
        let c := c || (s.pc == 0x90CC && s.y == 0x4B)
        go n e c s

/-- The log of every frame of a run from power-on. -/
def log (inputs : List UInt8) : List FrameLog :=
  (inputs.foldl (fun (acc : List FrameLog × NES) b =>
    let (l, s) := acc
    let (r, s) := frameLog b s
    (r :: l, s)) ([], initial)).1.reverse

/-- The state at the first handler entry of a frame, if there is one. -/
def firstEntry (b : UInt8) (s : NES) : Option NES :=
  go NES.frameFuel (startFrame b s)
where
  go : Nat → NES → Option NES
    | 0, _ => none
    | n + 1, s =>
      if s.frameDone then none else
        let pc := s.pc
        let s := (CPU.step.run s).2
        if s.pc == 0x8082 && pc != 0x8082 then some s else go n s

/-- The CPU side of an NES state. -/
def coreOf (s : NES) : Core :=
  ⟨⟨Bus.regs s, fun a => s.ram.get! a.toNat, fun a => s.prg.get! a.toNat, 0, false⟩, s.ctrl⟩

def ramAgree (x : NES) (t : Mach NES) : Bool :=
  (List.range 0x800).all fun i => x.ram.get! i == t.p.ram i.toUInt16

/-- The result of following one handler run on the NES and on `Mach NES` side by side. -/
structure Lockstep where
  /-- Registers and the device's clock agreed after every instruction, RAM agreed at the return,
  no fault was recorded, and the run returned. -/
  ok : Bool
  /-- Instructions in the run. -/
  steps : Nat
  /-- The run satisfied `Mach.Clears`. -/
  clears : Bool
  /-- RAM showed the level as left at some instruction. -/
  left : Bool
deriving Repr, DecidableEq

/-- Follow the handler run that starts at the entry state `x`. -/
def lockstep (x : NES) : Lockstep :=
  go 400000 x ((coreOf x).on x) 0 false false
where
  go : Nat → NES → Mach NES → Nat → Bool → Bool → Lockstep
    | 0, _, _, k, c, l => ⟨false, k, c, l⟩
    | n + 1, x, t, k, c, l =>
      let l := l || (t.p.ram 0x770 == 1 && (t.p.ram 0x75F != 0 || t.p.ram 0x75C != 0))
      if t.p.regs.pc == 0x8057 then ⟨ramAgree x t && t.ctrl == x.ctrl, k, c, l⟩ else
        let c := c || (t.p.regs.pc == 0x90CC && t.p.regs.y == 0x4B)
        let x := (CPU.step.run x).2
        let t := (CPU.step.run t).2
        if Bus.regs x == t.p.regs && t.dev.cyc == x.cyc && !t.p.bad then go n x t (k + 1) c l
        else ⟨false, k, c, l⟩

/-- Follow the first handler run entered in frame `i` of a run from power-on. -/
def lockstepAt (inputs : List UInt8) (i : Nat) : Option Lockstep :=
  (firstEntry (inputs.getD i 0) (at' inputs i)).map lockstep

end Smb.Plan.Replay

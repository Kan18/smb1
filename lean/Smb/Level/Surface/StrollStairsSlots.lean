import Smb.Level.Surface.StrollStairs
import Smb.Level.Play.Passes

/-!
# The second half of a frame from the pole into the stairs: the loop over the enemies, slot by slot

The check of the whole loop (`$AF03` to `$AF10`) takes long, so each slot has its own (`SlotOk`, in `StrollStairsSlot0` to `StrollStairsSlot5`), from what is known in front of the enemies to the same behind them.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- At the top of the loop, with slot `k` next. -/
def loopTop (k : UInt8) : List Box := lastBack.map fun b => { b with pc := 0xAF03, x := .set [k] }
/-- An instruction later: `$08` is the slot. -/
def loopIn (k : UInt8) : List Box := lastBack.map fun b => { b with pc := 0xAF05, x := .set [k], cells := sorted ((0x08, .set [k]) :: b.cells.filter (·.1 != 0x08)) }
def loopOut : List Box := lastBack.map fun b => { b with pc := 0xAF10 }
/-- Behind slot `k`. -/
def loopNext (k : UInt8) : UInt16 × List Box := if k = 5 then (0xAF10, loopOut) else (0xAF03, loopTop (k + 1))

/-- One slot. -/
def SlotOk (k : UInt8) : Prop :=
  (last.tripOk backTailHints (some (0xAF05, loopIn k)) (some 0xF9) backTail [] (loopTop k) [] && last.tripOk backTailHints (some (loopNext k)) (some 0xF9) backTail [] (loopIn k) []) = true
instance (k : UInt8) : Decidable (SlotOk k) := by unfold SlotOk; infer_instance

theorem SlotOk.passes {k : UInt8} (h : SlotOk k) : last.Passes backTail (loopTop k) (loopNext k).2 := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  exact (Area.passes last_limits (Area.routine last_loader) a).trans (Area.passes last_limits (Area.routine last_loader) b)

/-- The rest: up to the loop, and behind it. -/
def tailCutsLoop : List (Play.Kind × Cut × Follow) := (.must, last.passCut 0xAF03 (loopTop 0) loopOut, backTail) :: tailCutsBack

/-- **The checks of the second half.** -/
structure TailOk : Prop where
  loop : last.Passes backTail (loopTop 0) loopOut
  rest : last.tripOk backTailHints none none backTail tailCutsLoop lastBack [] = true

end Smb.Level.Surface.Home

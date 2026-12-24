import Smb.Level.Surface.StrollGo
import Smb.Level.Surface.StrollPush
import Smb.Level.Surface.HaltKit
import Smb.Level.Surface.CastleFree

/-!
# A frame of the walk to the castle at any height: its two halves

`$0E` is 5 and `$746` is 0; nothing is asked of his height, his size, `$747`, the screen or the map. The first half is `autoJoint`, his routine as a function, and
the push at a wall behind it. The checks need only that he is between pixels `$C6B` and `$CC7` behind his movement: there no tile of the pole is in his reach. That takes two
boxes (`strollBands`), since with all these pixels in one the columns 6 and 7 of the buffer are joined, and the pole is in column 6.

A wall on his right clears bit 0 of `$490`, and then `PlayerEndLevel` counts `$746` up. The two boxes at the enemies keep the two cases apart. In the second the star flag
may count `$746` further in the same frame; the mark at `GameTimerFireworks` allows it (`wallTail`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- What only his routine and the push write, and the clocks behind the timers. -/
def strollKeep : List UInt16 := colliding.held ++ [0x0E, 0x6FF, 0x747, 0x77F, 0x783, 0x789, 0x759]
def fallCells : List UInt16 := [0x1D, 0x9F, 0x433]
/-- In front of his movement. -/
def strollHead : Follow := { held := strollKeep ++ fallCells ++ [0x490, 0x746, 0x74E] }
/-- Behind it: the collision may land him or let him fall. He may also leave the screen at the bottom: then `$0E` is 6. -/
def strollPast : Follow := { held := strollKeep.filter (· != 0x0E), loose := [(0x0E, .set [5, 6]), (0x9F, .set [0, 1, 0xFC, 0xFE]), (0x433, .set [0]), (0x1D, .set [0, 1, 2])] }
/-- Behind the push at a wall, which is the last thing that the collision does. -/
def strollPushed : Follow := { strollPast with held := 0x490 :: strollKeep.filter (· != 0x0E) }
/-- At the enemies and behind them. The loader has its own cells. -/
def strollSpare : List UInt16 := strollKeep.filter fun a => ![0x73D, 0x71F, 0x725, 0x726, 0x72C].contains a
def wallTail : Follow := { held := strollSpare ++ fallCells ++ [0x490] }
def strollTail : Follow := { held := strollSpare ++ fallCells ++ [0x490, 0x746] }

/-- Pixels `$C00 + a` to `$C00 + b`, in state 0, 1 or 2, with Right held and nothing else. -/
def reachAt (a b : Nat) : Cells := [(0x0A, .set [0]), (0x0B, .set [0]), (0x0C, .set [1]), (0x1D, .set [0, 1, 2]), (0x6D, .set [0x0C]), (0x86, .set ((List.range (b + 1 - a)).map fun i => (a + i).toUInt8))]
/-- `$490` with bit 0 set (no wall on his right), and `$490` after a push to the left: each collision starts it at `$FF`. -/
def odds : VS := .set ((List.range 128).map fun i => (2 * i + 1).toUInt8)
def evens : VS := .set [0xFE]
/-- Where he is behind his movement. -/
def strollBands : List Cells := [(0x490, odds) :: reachAt 0x6B 0x6D, (0x490, odds) :: reachAt 0x6E 0xC7]

def stStroll : Cells := (0x0E, .set [5]) :: slotCells ++ [(0x70B, .set [0]), (0x746, .set [0])]
def lastStroll : List Box :=
  [midBox ((0x0E, .set [5, 6]) :: slotCells) [(0x490, odds), (0x70B, .set [0]), (0x746, .set [0])],
    midBox ((0x0E, .set [5, 6]) :: slotCells) [(0x490, evens), (0x70B, .set [0]), (0x746, .set [1])]]

def strollHeadHints : String := lastHints ++ pole ++ stroll ++ "track 490\ntrack 86\ntrack 6d\nsplitcr 490 b0e9 dfff\nsplitcr 746 b2e9 b2ff\nsplitcr 746 aef3 aef8\nsplitcb 6 dd60 de88 6 7\n"
def strollTailHints : String := tailHints ++ "\ntrack e\ntrack 746\ntrack 747\ntrack 6fc\ntrack 70b\n" ++ stroll ++ slide ++ "forkabs c047 746\n"

/-- `GameTimerFireworks`, the star flag's task 1. It is reached only with `$746` = 1, so a box there knows it. -/
def seenCut (g : Global) (pc : UInt16) (l : Cells) : Cut where
  pc := pc
  pre b := l.all fun d => (known g b d.1).sub d.2
  after b := [b]
def seenJoint (A : Area) (hl : A.limitsOk = true) (pc : UInt16) (l : Cells) : Joint A where
  cut := seenCut A.G pc l
  eff r r' := r' = r ∧ ∀ d ∈ l, d.2.mem (r d.1) = true
  sound := fun {x _} _ hpre f _ => Thru.here f.hold.bad (f.mem.quiet hl) ⟨⟨x, List.mem_singleton.2 rfl, f⟩,
    ⟨rfl, fun d hd => VS.sub_sound (List.all_eq_true.1 hpre d hd) (known_mem f.hold d.1)⟩, fun _ _ => rfl⟩

def autoAlt (c : Cut) (alts : List Cells) : Cut := { c with after := fun b => (c.after b).flatMap fun y => alts.map fun l => { y with cells := sorted (l ++ y.cells) } }
def headCutsA : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut last.G, strollHead), (.gate, masterCut, strollHead), (.each, autoAlt (autoCut last.G) strollBands, strollPast), (.opt, sideCut last.G, strollPushed)]
def tailCutsA : List (Play.Kind × Cut × Follow) :=
  [(.opt, seenCut last.G 0xD2F2 [(0x746, .set [1])], wallTail), (.must, loadCut last.G last.ext[0]!, strollTail)]
def strollWatch : List UInt16 := strollHead.held ++ slots ++ [0x70B]

end Smb.Level.Surface.Home

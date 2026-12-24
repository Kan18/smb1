import Smb.Model.Game.Ext
import Smb.Sim.Stage
import Smb.Plan.Interface

/-!
# The game model for 1-1: tracked cells, the state, the view

Nothing about the ROM is proved here. The step is `Smb.Exec.Game.playStepG`
(`Smb/Exec/Game/Step.lean`) over `Smb.Model.Game.fnsG` (`Ext.lean`); `StepEq.lean` pins it to `playStep`.

* `Game` is RAM on the cells tracked in the current phase (`track`, a subset of `Mcell`), zero
  elsewhere, plus `Ext`. `$41C` is never tracked.
* Cost 2 for the `InitializeArea` run (mode 1, task 0), 1 otherwise.
-/
namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim

/-! ## Tracked cells -/

/-- The cells tracked in every phase. -/
def trkAll : List UInt16 :=
  [0x770, 0x772, 0x77F, 0x747, 0x776, 0x777, 0x009,
   0x75F, 0x75C, 0x760, 0x74E, 0x759,
   0x753, 0x77A, 0x754, 0x756, 0x75A, 0x75B, 0x75D,
   0x761, 0x762, 0x763, 0x764, 0x766, 0x767,
   0x7FC, 0x7FD, 0x76A, 0x76B,
   0x769, 0x752, 0x751,
   0x7A0, 0x7A2, 0x780, 0x73C, 0x71E, 0x71F, 0x758]

/-- Added in game mode from the area load on (`T_AREA`): the area pointer and the game clock. -/
def trkArea : List UInt16 := [0x750, 0x757, 0x7F8, 0x7F9, 0x7FA]

/-- The joypad cells: written by `ReadJoypads` before anything reads them. Never tracked. -/
def joyCell (i : UInt16) : Bool := i == 0x6FC || i == 0x6FD

/-- The cells `Game` keeps exactly, by the phase of the RAM `r` (`$770`, `$772`). -/
def track (r : Ram) (i : UInt16) : Bool :=
  Mcell i && !joyCell i &&
    (if r 0x770 != 1 then trkAll.contains i
     else if r 0x772 == 0 then trkAll.contains i || trkArea.contains i
     -- `$300-$3FF` is VRAM buffer 2 during the loads (`T_PLAY3`); the flag's `$D4`/`$41C` only while slot 5
     -- holds the flag (`T_FLAG`), since the enemy loop writes them for any other slot-5 object.
     else if 0x300 ≤ i && i < 0x400 then r 0x772 == 3
     else if i == 0x41C then false   -- never tracked (the slide's two outcomes, `Ext.lean` `flagO`)
     else if i == 0xD4 then r 0x1B == 0x30
     else true)

/-! ## The state -/

structure Game where
  ram : Vector UInt8 0x800
  ext : Ext
deriving DecidableEq

/-- RAM on the tracked cells, zero elsewhere. -/
def canon (r : Ram) : Vector UInt8 0x800 :=
  Vector.ofFn fun i => let a := i.val.toUInt16; if track r a then r a else 0

def ofRam (r : Ram) : Game := ⟨canon r, default⟩

def view (c : Plan.Core) : Game := ofRam c.p.ram

/-- The model's RAM: the tracked cells, zero elsewhere. -/
def toRam (g : Game) : Ram := fun a => (g.ram[a.toNat]?).getD 0

/-! ## Cost and joypads -/

/-- The frames a run from RAM `r` is charged: 2 for the area load. -/
def cost (r : Ram) : Nat := if r 0x770 = 1 ∧ r 0x772 = 0 then 2 else 1

/-- The joypad pairs a byte `b` stands for: player 1 reads `$6FC`; on player 2's turn Mario reads `$6FD` and
`PauseRoutine` reads `$6FC`, of which only Start matters. -/
def pads (r : Ram) (b : UInt8) : List (UInt8 × UInt8) :=
  if r 0x753 = 0 then [(b, 0)] else [(0, b), (0x10, b)]

end Smb.Model.Game

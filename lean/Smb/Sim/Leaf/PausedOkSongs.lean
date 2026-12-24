import Smb.Sim.Leaf.PausedOkTone

/-! The 1-1 surface intro, ground theme and underground theme. Like old
RomSoundRouteMusicRows.headerOK, each return row is tied to an actual ROM
header. Square/SFX queues, timers, music cursors, controller bytes, registers
and the device are not fixed by these rows. -/
namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Plan

inductive PlaySong | intro | ground | underground deriving DecidableEq, Repr

/-- Field data common to the buffered track and its loaded header.
F90C indexes the ROM headers at F90D. -/
def musicCells (area index ground : UInt8) : List (UInt16 × UInt8) :=
  let header := 0xF90D + romI (0xF90C + index.toNat)
  [(0xF3,0), (0xF4,area), (0xF5,(romI (header+1)).toNat.toUInt8),
   (0xF6,(romI (header+2)).toNat.toUInt8), (0xFB,0), (0xFC,0), (0x7B1,0),
   (0x7C1,(romI (header+5)).toNat.toUInt8), (0x7C5,0), (0x7C7,ground)]

def songInput : PlaySong → List (UInt16 × UInt8)
  | .intro => musicCells 1 17 17
  | .ground => musicCells 1 18 18
  | .underground => musicCells 4 11 16

def songNext : PlaySong → List (UInt16 × UInt8)
  | .intro => musicCells 1 18 18
  | .ground => musicCells 1 19 19
  | .underground => musicCells 4 11 16

private def singletons (row : List (UInt16 × UInt8)) : List (UInt16 × Abs.VS) :=
  row.map fun p => (p.1, .set [p.2])

def SongAt (song : PlaySong) (r : Ram) : Prop :=
  ∀ p ∈ songInput song ++ [(0x770,1), (0x7C6,0), (0xFA,0), (0xFD,0)], r p.1 = p.2

def songSpec (s : PlaySong) : Spec where
  site := 0x80E4
  s := 0xFC
  depth := 6
  pre := []
  cases := [singletons (songInput s ++ [(0x770,1),(0x7C6,0),(0xFA,0),(0xFD,0)])]
  post := some [singletons (songInput s),singletons (songNext s)]
  text := "entry 80E4 FC\nnes\nexit 80E7\ntrack 1e0 1ff\ntrack f3 ff\ntrack 7b0 7ca\ntrack 770\nsplitc f5 7c7\nsplita f6f1 f6f5\nsplity f6d1 f710\n" ++
    "\n".intercalate ((songInput s ++ [(0x770,1),(0x7C6,0),(0xFA,0),(0xFD,0)]).map fun (av : UInt16 × UInt8) =>
      "cell " ++ Abs.hex av.1.toNat ++ " " ++ Abs.hex av.2.toNat) ++ "\n" ++
    "\n".intercalate ((spec_sound.text.splitOn "\n").filter (·.startsWith "p "))
  dom := spec_sound.dom

def songs := [PlaySong.intro, .ground, .underground]

theorem songChecks : songs.all (fun s => (songSpec s).check) = true := by native_decide

end Smb.Sim.Leaf.Ok

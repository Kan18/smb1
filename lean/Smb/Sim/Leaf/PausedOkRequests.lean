import Smb.Sim.Leaf.PausedOkSongs

/-! Fresh requests follow the event/area priority and the 49-header audit in
old RomSoundRouteQueued and RomSoundRouteMusicRows. The guard excludes a
pending noise SFX. Square SFX and the prior music pointer remain arbitrary. -/
namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf

def requestByte (bit : Nat) : UInt8 := (2^bit : Nat).toUInt8

def requestHeader (event : Bool) (bit : Nat) : Nat :=
  if event then bit+1 else if bit = 0 then 17 else bit+9

def requestReturn (event : Bool) (bit : Nat) : List (UInt16 × UInt8) :=
  let idx := requestHeader event bit
  let h := 0xF90D + romI (0xF90C + idx)
  [(0xF3,0), (0xF5,(romI (h+1)).toNat.toUInt8), (0xF6,(romI (h+2)).toNat.toUInt8),
   (0x7C1,(romI (h+5)).toNat.toUInt8)] ++ (if event then [(0xF4,0)] else [])

private def requestCells (event : Bool) (bit : Nat) : List (UInt16 × UInt8) :=
  [(0x770,1),(0xFA,0),(0x7C6,0),(0xFD,0),(0xF3,0)] ++
  (if event then [(0xFC,requestByte bit)] else [(0xFC,0),(0xFB,requestByte bit)])

private def values (cs : List (UInt16 × UInt8)) := cs.map fun p => (p.1,Abs.VS.set [p.2])

def queuedSpec (event : Bool) (bit : Nat) : Spec where
  site := 0x80E4
  s := 0xFC
  depth := 6
  pre := []
  cases := [values (requestCells event bit)]
  post := some [values (requestReturn event bit)]
  text := "entry 80E4 FC\nnes\nexit 80E7\ntrack 1e0 1ff\ntrack f3 ff\ntrack 7b0 7ca\ntrack 770\nsplita f6f1 f6f5\nsplity f6d1 f710\n" ++
    "\n".intercalate ((requestCells event bit).map fun av => "cell " ++ Abs.hex av.1.toNat ++ " " ++ Abs.hex av.2.toNat) ++ "\n" ++
    "\n".intercalate ((spec_sound.text.splitOn "\n").filter (·.startsWith "p "))
  dom := spec_sound.dom

theorem queuedChecks : [false,true].all (fun ev => (List.range 8).all fun n => (queuedSpec ev n).check) = true := by
  native_decide

end Smb.Sim.Leaf.Ok

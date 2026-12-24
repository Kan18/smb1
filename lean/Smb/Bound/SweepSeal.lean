import Smb.Bound.SweepCheckpoint

/-! Executable certificates: checking any batch only needs the cartridge
and the executable checker. The physical proof links the certificates
afterwards via `SweepSegments.segment_of_check`. -/
namespace Smb.Bound.Sweep
open Smb.Abs

abbrev Keys := List UInt16

def policy (fuel : Nat) (keys : Keys) : Policy :=
  ⟨titleScan,fuel,back,fun m => entry m.node.g,keys⟩

def initialLayer : Layer := { ready := [cold] }

def preControl (s : Node) : Bool :=
  excludes s.g 0x770 1 || excludes s.g 0x772 3 || excludes s.g 0x0E 8

def containsAll (dst src : List Node) : Bool :=
  src.all fun s => dst.any (s.sub ·)

def encompasses (dst src : Layer) : Bool :=
  containsAll dst.ready src.ready && containsAll dst.later src.later

def batch (q : Policy) (test : Node → Bool) (dst : Layer) : Nat → Layer → Bool
  | 0,src => encompasses dst src
  | n+1,src =>
    let r := src.result q
    src.ready.all test && r.1 && batch q test dst n r.2

end Smb.Bound.Sweep

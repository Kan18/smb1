import Smb.Exec.PoleSoon

/-!
# How he can hold the flagpole low in the ninth movement

From below `$C50B` / 16 = 3152.7 pixels a low grab is in the ninth movement at the earliest (`seven_ok`), and there are some. `fair`: those whose way over the pole is long,
by `$45`, the fraction of his place and `$700`. `ninthOk`: every low grab in the ninth movement is `fair`. From `$C50B` on a C++ copy finds another one, at 3158 + 11/16 pixels.

A layer `r` is the set of states with `r` movements to go, the grab's own among them. With 7 to go or fewer everything below 3155.5 pixels is harmless (`seven_ok`), and with 8
everything below 3153, so the starts are the 35 places from `$C4E8` on. A module of its own, for the reason given in `Smb.Exec.LaunchOk`.
-/
namespace Smb.Exec.PoleSoon
open Smb.Exec.Launch
open Smb.Exec.PoleBase (sv)
open Smb.Exec.PoleRight (keys keyNo)

/-- At `q` / 16 pixels, with `$45` = `md` and `$700` = `xa` (or its class) behind the movement. -/
def fair (q : Int) (md xa : UInt8) : Bool := md == 2 || (md == 1 && decide (q % 16 < 11) && decide (xa < 0x1C)) || decide (q % 16 < 3)
/-- One more movement is a low grab that is not `fair`. -/
def unfair (t : Tabs) (s : HS) : Bool :=
  s.mode == some .s2 && (t[s.hit]!.2[keyNo s.x]!).any fun p => inReach ((s.q + sv p.v) / 16) && !fair (s.q + sv p.v) (stoppedL p p.v).md p.xa

def nearer (r : Nat) : Int := if r < 8 then 50488 else 50768 - 40 * r
def startsNinth : List HS :=
  (spots.filter fun q => nearer 9 ≤ q && q < 50443).flatMap fun q => optModes.flatMap fun m => if 9 < need m then [] else keys.map fun x => ⟨q, x, m, 4⟩
def layersNinth (t : Tabs) (rk : Array Nat) : List ByteArray :=
  let (l, h) := startsNinth.foldl (visit rk nearer 9) ([], empty ())
  grow t rk nearer 9 l [h]

/-- With one movement to go nothing `unfair`; before that, into the next layer. -/
def lastOk (t : Tabs) (rk : Array Nat) (h : ByteArray) : Bool :=
  spots.all fun q => keys.all fun x => hits.all fun k => !inSet rk h ⟨q, x, some .s2, k⟩ || !unfair t ⟨q, x, some .s2, k⟩
def nextOk (t : Tabs) (rk : Array Nat) (r : Nat) (h h' : ByteArray) : Bool :=
  spots.all fun q => keys.all fun x => optModes.all fun m => hits.all fun k =>
    let s : HS := ⟨q, x, m, k⟩
    !inSet rk h s || (succ t s).all fun u => drop nearer r u || inSet rk h' u

def ninthOk : Bool :=
  let t := tabs ()
  let rk := rank ()
  let L := layersNinth t rk
  startsNinth.all (fun s => drop nearer 9 s || inSet rk (L[9]!) s) && lastOk t rk (L[1]!) && (List.range 8).all fun r => nextOk t rk (r + 1) (L[r + 2]!) (L[r + 1]!)

theorem ninth_ok : ninthOk = true := by native_decide
end Smb.Exec.PoleSoon

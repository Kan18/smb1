import Smb.Bound.SweepFresh
import Smb.Bound.SweepClosure
import Smb.Bound.SweepDrainCheck

/-!
# A timed menu sweep with static game-start rows

Retain title mode for timed expiry. As soon as the RAM mask has
definitely left title mode it must either pass the full normal-control
entry test or be covered by a separately certified pre-control row.
A handoff is never inferred merely from an attempted Start press.
-/
namespace Smb.Bound.Sweep

def lateKeys : Keys :=
  [0x770,0x772,0x73C,0x71E,0x7A0,0x77F,0x0E,0x773,
   0x300,0x340,0x776,0x6D4,0x6E0]

def waitingMenu (s : Node) : Bool := excludes s.g 0x770 1

def lateZone : Strategy := fun _ => (randomFree,45000)

def advancesMenu (rows : List Node) (dst : Layer) (n : Nat) (src : Layer) : Bool :=
  drain (profile phased 45000 lateKeys) waitingMenu (catches rows handed) dst n src

theorem join_closes {f : Strategy} {exit : Node → Bool} {src dst : List Node} {n : Nat}
    (head : closesAll f exit (src.take n) dst = true)
    (tail : closesAll f exit (src.drop n) dst = true) :
    closesAll f exit src dst = true := by
  unfold closesAll at *
  rw [← List.take_append_drop n src,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨head,tail⟩

end Smb.Bound.Sweep

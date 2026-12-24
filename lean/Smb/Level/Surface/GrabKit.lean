import Smb.Level.Surface.GrabRoute
import Smb.Level.Surface.HaltKit
import Smb.Level.Surface.GrabFlag

/-!
# The second half of a frame in which someone may take the pole: its cuts

At the enemies he is not on the pole (`freeT`), and then he is not at the end, or he is (`gripT`), and then he is hurt, or keeps the pole, or has slid down at once. The first half is in
`GrabFore`.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-! ## At the enemies -/

def freeV : VS := .set [3, 6, 8, 9, 0xA, 0xB, 0xC]
/-- Not on the pole: `$0E` gets neither 4 nor 5. -/
def loose : Follow := { held := [], loose := [(0x0E, freeV)] }
/-- What stays as the grab leaves it. -/
def gripped : List UInt16 := [0x0E, 0x1D, 0x33, 0x6D, 0x86, 0xB5, 0xCE, 0x10F, 0x705, 0x70F, 0x713, 0x714, 0x723, 0x754]
def freeC : Cells := [(0x0E, freeV)]
def gripC : Cells := [(0x0E, .set [4]), (0x1D, .set [3]), (0x57, .set [0])]
def grabEnd : List Box := [midBox freeC [], midBox gripC []]
/-! ## The second half -/

def loadG : Joint last :=
  loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) (0x57 :: gripped) (by native_decide)
theorem last_struck : last.puts (hitCells [9, 0xA, 0xB, 0xC]) = true := by native_decide
/-- What touches him: he grows, is hurt, dies, or takes a flower. Twice: with `$747` at `$FF` nothing but the time can hit him again. -/
def hitF : Joint last := hitJoint last last_limits [9, 0xA, 0xB, 0xC] last_struck
def freeT : Tail last := ⟨(midBox freeC []).cells, loose, [(.opt, hitF, loose), (.opt, hitF, loose), (.must, loadG, loose)]⟩
/-- `KillPlayer` clears `$57` again, and whoever is hurt gets small. -/
def grip : Follow := { held := gripped, loose := [(0x57, .set [0])] }
def hurt : Follow := { held := [], loose := [(0x0E, .set [0xA, 0xB])] }

theorem last_hits : last.puts (hitCells [0xA, 0xB]) = true := by native_decide
def hitG : Joint last := hitJoint last last_limits [0xA, 0xB] last_hits
def gripT : Tail last := ⟨(midBox gripC []).cells, grip, [(.opt, hitG, hurt), (.must, flagJ, grip), (.opt, hitG, hurt), (.must, loadG, grip)]⟩
def tailH : String := tailHints ++ slide
def tailTOk (t : Tail last) : Bool := last.tripOk tailH none none t.m (cuts2 t.js) [tailAt 0xAEF6 t.cells] []

end Smb.Level.Surface.Grab

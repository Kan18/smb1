import Smb.Level.Play.Walk
import Smb.Level.Play.Early
import Smb.Level.Play.NormalData

/-!
# Mario's way from the start of 1-1

The early part of 1-1's main area again, now followed frame by frame while Mario is in normal control.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def walkHints : String := frameHints ++ normalHints

theorem early_move : early.moveOk frameHints = true := by native_decide
theorem early_push : early.pushOk = true := by native_decide
theorem early_keeps : early.loadKeeps loadMore = true := by native_decide

def early_walk : List (Joint early × Follow) :=
  walkJoints early early_move early_limits early_push early_loads (Area.loads early_loader) early_keeps

set_option maxRecDepth 100000 in
theorem early_walk_start : early.startOk (watched normalStart beforeMove) = true := by native_decide

set_option maxRecDepth 100000 in
theorem early_walk_frame : early.frameOk walkHints normalStart beforeMove
    [(moveCut early.G, colliding), (pushCut, colliding), (markCut, afterMove), (loadCut early.G early.ext[0]!, afterMove)] = true := by native_decide

/-- **1-1 from a state of play in normal control**, for as long as the loader cannot have reached the flagpole: no run of the
handler goes wrong or leaves the level, and Mario is never past the envelope. `base` is where he starts, `age` how much of
the acceleration is behind him. -/
theorem early_way {T base offset age b : Nat} (h : b + 3 * T < 3072) (h3 : base + 640 * (age + T) < 256 * 0xFF00) :
    Leg early.spec T (fun q c => Walking early base offset age b q c)
      fun q c => Interrupted early base offset age b q c ∨ Entry early.Off c :=
  walk_leg (hm := early_move) (hl := early_limits) (hp := early_push) (hf := early_loads) (E := Area.loads early_loader) (hk := early_keeps)
    early_walk_start early_walk_frame (Area.routine early_loader) early_leaves (by simpa using h) (by rw [early_last]; omega) h3

#print axioms early_way
end Smb.Level.Play

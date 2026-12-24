import Smb.Level.Play.Handler
import Smb.Level.Play.Cuts
import Smb.Level.Play.UnderData
import Smb.Level.Play.LoaderData
import Smb.Level.Play.FrameData

/-!
# World 1-2's underground area: a second level with no new proof

Everything here is `Main.lean` again with another data file. The file was made with `tools/sum/gen` (`area`, `loader`,
`area.py`, `grow.py`) from runs of the game in this area; the code hints (`frame.cfg`, `loader.cfg`) are the ones 1-1
uses, with what 1-2's new routines needed added to them. The area's event is leaving World 1-2 (`under.spec`), and the
instruction that leaves it is the warp zone's write of the world number, `$DF26`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def under : Area := .ofText underText

set_option maxRecDepth 100000 in
theorem under_loader : under.routineOk loaderHints 0xAF92 0xF9 = true := by native_decide

set_option maxRecDepth 100000 in
theorem under_frame : under.frameOk frameHints [] loading [(scrollCut, loading), (loadCut under.G under.ext[0]!, loading)] = true := by native_decide

set_option maxRecDepth 100000 in
theorem under_start : under.startOk (watched [] loading) = true := by native_decide

theorem under_limits : under.limitsOk = true := by native_decide
theorem under_scroll : under.free Scroll.moved = true := by native_decide
theorem under_loads : under.loadFits 0xFF = true := by native_decide

theorem under_level : under.world = 0 ∧ under.level = 1 ∧ under.leaves = [0xDF26] := by native_decide

def under_joints : List (Joint under × Follow) :=
  [(scrollJoint under under_limits under_scroll, loading), (loadJoint under under_limits under_loads (Area.loads under_loader), loading)]

theorem under_needs (r : Ram) : Needs loading under_joints r := by
  refine Needs.trivial (fun j hj r => ?_) r
  simp only [under_joints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · trivial
  · exact UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt)

/-- **A handler run in 1-2's underground area.** From any state that fits the condition it is fault-free, takes one
frame, and returns into such a state again, or into one where play has ended, unless it gets to the warp zone's write. -/
theorem under_handler {c : Plan.Core} (he : Entry under.Between c) (stay : ¬ under.Exits c) :
    Safe under.spec c ∧ ∀ n c', Tick under.spec c n c' →
      n = 1 ∧ Entry (fun r => (under.Between r ∧ Trail loading (effsOf under_joints) c.p.ram r) ∨ under.Off r) c' :=
  Area.handler (js := under_joints) under_start under_frame (Area.routine under_loader) he (fun _ h => absurd h List.not_mem_nil) stay (under_needs _)

/-- Play in the underground area as a leg, given a timing invariant. -/
theorem under_leg {T : Nat} (I : Cls) (fits : ∀ q c, I q c → Entry under.Between c)
    (stay : ∀ q c, q < T → I q c → ¬ under.Exits c)
    (step : ∀ q c c', q + 1 < T → I q c → Tick under.spec c 1 c' → Entry under.Between c' →
      Trail loading (effsOf under_joints) c.p.ram c'.p.ram → I (q + 1) c') :
    Leg under.spec T I fun _ c => Entry under.Off c :=
  Area.leg (js := under_joints) under_start under_frame (Area.routine under_loader) I fits stay
    (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ => under_needs _) step

#print axioms under_leg
end Smb.Level.Play

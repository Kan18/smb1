import Smb.Level.Play.Handler
import Smb.Level.Play.Cuts
import Smb.Level.Play.MainData
import Smb.Level.Play.LoaderData
import Smb.Level.Play.FrameData

/-!
# 1-1's main area

Relation 0 ties the enemy list's cursor to the area's list, 1 ties the sprite offsets together, 2 says the overworld
tune is at one of its parts, 3 lists the states of the level loader, 4 says that only the flagpole can raise the
sixth slot's flag to 2, and 5 that the two upload buffers hold whole records. The external routine is the level loader `$92B0`, with one case for each of its states; its region starts at the call, `$AF8F`, so that the call splits into the cases.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def main : Area := .ofText mainText

set_option maxRecDepth 100000 in
theorem main_loader : main.routineOk loaderHints 0xAF92 0xF9 = true := by native_decide

set_option maxRecDepth 100000 in
theorem main_frame : main.frameOk frameHints [] loading [(scrollCut, loading), (loadCut main.G main.ext[0]!, loading)] = true := by native_decide

set_option maxRecDepth 100000 in
theorem main_start : main.startOk (watched [] loading) = true := by native_decide

theorem main_limits : main.limitsOk = true := by native_decide
theorem main_scroll : main.free Scroll.moved = true := by native_decide
theorem main_loads : main.loadFits 0xFF = true := by native_decide

/-- The two cuts of a frame in the main area: the scroll, then the level loader. -/
def main_joints : List (Joint main × Follow) :=
  [(scrollJoint main main_limits main_scroll, loading), (loadJoint main main_limits main_loads (Area.loads main_loader), loading)]

theorem main_needs (r : Ram) : Needs loading main_joints r := by
  refine Needs.trivial (fun j hj r => ?_) r
  simp only [main_joints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · trivial
  · exact UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt)

/-- What they do, in order. -/
def moves : List ((Ram → Ram → Prop) × Follow) := [(Scroll.Scrolled, loading), (Loaded main.listEnd main.lastCol, loading)]

/-- The area's event is the level's: leaving World 1-1. -/
theorem main_spec : main.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

/-- **A handler run in 1-1's main area.** From any state that fits the condition it is fault-free, takes one frame, and
returns into such a state again, or into one after a death or a change of area, unless it leaves the level. `Trail moves`
says how the screen and the level loader move. -/
theorem main_handler {c : Plan.Core} (he : Entry main.Between c) (stay : ¬ main.Exits c) :
    Safe main.spec c ∧ ∀ n c', Tick main.spec c n c' →
      n = 1 ∧ Entry (fun r => (main.Between r ∧ Trail loading moves c.p.ram r) ∨ main.Off r) c' :=
  Area.handler (js := main_joints) main_start main_frame (Area.routine main_loader) he (fun _ h => absurd h List.not_mem_nil) stay (main_needs _)

/-- Play in the main area as a leg, given a timing invariant. -/
theorem main_leg {T : Nat} (I : Cls) (fits : ∀ q c, I q c → Entry main.Between c)
    (stay : ∀ q c, q < T → I q c → ¬ main.Exits c)
    (step : ∀ q c c', q + 1 < T → I q c → Tick main.spec c 1 c' → Entry main.Between c' →
      Trail loading moves c.p.ram c'.p.ram → I (q + 1) c') :
    Leg main.spec T I fun _ c => Entry main.Off c :=
  Area.leg (js := main_joints) main_start main_frame (Area.routine main_loader) I fits stay
    (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (fun _ c _ _ => main_needs _) step

#print axioms main_leg
end Smb.Level.Play

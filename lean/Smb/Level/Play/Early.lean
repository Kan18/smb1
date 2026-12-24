import Smb.Level.Play.Progress
import Smb.Level.Play.EarlyData
import Smb.Level.Play.EarlyLoaderData
import Smb.Level.Play.FrameData

/-!
# 1-1's main area before the flagpole is loaded

Until the level loader has reached column 192, six columns before the pole, there is no tile of the pole, no flag and no
castle. The check of a frame shows that the instruction that leaves the level cannot be reached. The loader cannot
outrun the screen (`Progress`), so this lasts a number of frames that depends only on where the loader is at the start.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def early : Area := .ofText earlyText

set_option maxRecDepth 100000 in
theorem early_loader : early.routineOk earlyLoaderHints 0xAF92 0xF9 = true := by native_decide

set_option maxRecDepth 100000 in
theorem early_frame : early.frameOk frameHints [] loading [(scrollCut, loading), (loadCut early.G early.ext[0]!, loading)] = true := by native_decide

set_option maxRecDepth 100000 in
theorem early_start : early.startOk (watched [] loading) = true := by native_decide

theorem early_limits : early.limitsOk = true := by native_decide
theorem early_scroll : early.free Scroll.moved = true := by native_decide
theorem early_loads : early.loadFits 11 = true := by native_decide
theorem early_leaves : early.leaves = [] := by native_decide
theorem early_last : early.lastCol = 202 := by native_decide
theorem early_spec : early.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

def early_joints : List (Joint early × Follow) :=
  [(scrollJoint early early_limits early_scroll, loading), (loadJoint early early_limits early_loads (Area.loads early_loader), loading)]

theorem early_needs {fin : UInt8} {b : Nat} {r : Ram} (p : Behind fin b r) (hb : b + 3 < 3072) : Needs loading early_joints r := by
  have page {b : Nat} {r a : Ram} (p : Behind fin b r) (hb : b < 3072) (h : ∀ i ∈ loading.held, a i = r i) : a 0x725 ≤ 11 := by
    rw [h 0x725 (by decide)]; exact UInt8.le_iff_toNat_le.2 (p.page (n := 11) hb)
  refine ⟨fun _ => ⟨fun _ => trivial, fun a ha => ⟨page p (by omega) ha.1, fun _ _ => trivial⟩⟩, fun a ha => ⟨trivial, fun b' hb' => ?_⟩⟩
  exact ⟨fun _ => trivial, fun c hc => ⟨page ((p.congr ha.1).scrolled hb') hb hc.1, fun _ _ => trivial⟩⟩

/-- **A minimum time in 1-1's main area, with nothing left to assume.** Let the loader be at most `b` pixels in at a state
of play, with no pole loaded. For `(3072 - b) / 3` frames from there, whatever is pressed, every handler run is
fault-free and World 1-1 is not left (`early_spec`: the area's event is `oneOne`'s). A death or a change of area (the
pipe) ends the leg. -/
theorem early_leg {T b : Nat} (hb : b + 3 * T < 3072) :
    Leg early.spec T (fun q c => Entry early.Between c ∧ Behind early.listEnd (b + 3 * q) c.p.ram)
      fun _ c => Entry early.Off c :=
  Area.leg (js := early_joints) early_start early_frame (Area.routine early_loader) _ (fun _ _ h => h.1)
    (fun _ c _ _ => Area.no_exit early_leaves c)
    (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (fun q c hq h => early_needs h.2 (by omega))
    fun q c c' hq h _ e t => ⟨e, (h.2.frame (col := early.lastCol) (by rw [early_last]; omega) t).mono (by omega)⟩

#print axioms early_leg
end Smb.Level.Play

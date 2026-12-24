import Smb.Level.Surface.PurseCuts

/-!
# A check beside `PurseCuts`: from the sixth turn on, with a power-up in the sixth slot

The goombas are far. Whoever is hurt then was hurt by a slot that has been erased (a power-up that falls below the screen), with `$23` = 0 at the end of the frame.
-/
namespace Smb.Level.Surface.Purse
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface Smb.Level.Surface.Hurts

def upC : Cells := [(0x14, .set [1, 2]), (0x1B, .set [0x2E])]
def zeroM : Follow := { held := [], loose := [(0x23, .set [0])] }
def bothM : Follow := { held := [0x0E, 0x23] }
/-- A joint with more asked of the box in front of it. -/
def factWith {A : Area} (j : Joint A) (l : Cells) : Joint A where
  cut := { j.cut with pre := fun b => j.cut.pre b && l.all fun d => (known A.G b d.1).sub d.2 }
  eff r r' := j.eff r r' ∧ ∀ d ∈ l, d.2.mem (r d.1) = true
  need := j.need
  sound := fun {x c} hpc hpre f n => by
    obtain ⟨p, k⟩ := Bool.and_eq_true_iff.1 hpre
    exact (j.sound hpc p f n).mono fun c' ⟨a, b, s⟩ => ⟨a, ⟨b, fun d hd => VS.sub_sound (List.all_eq_true.1 k d hd) (known_mem f.hold d.1)⟩, s⟩

/-- `InjurePlayer`, `$D92C` to `$D955`, whatever it does. -/
def anyPre : Cells := [(0x0E, .set [8]), (0x747, .set [0])]
def anyNew : Cells := [(0x0E, .set [8, 0xA, 0xB]), (0x747, .set [0, 0xFF])]
def anyFam : List Family := [⟨allW 0x1F5, [⟨anyPre, [anyNew]⟩]⟩]
theorem any_ok : last.familiesOk cutHints .top 0xD92C 0xD955 0xF5 anyFam = true := by native_decide
def anyJ : Joint last := stretchJoint last any_ok (allW 0x1F5) anyPre [anyNew] (by native_decide) (by decide) (fun _ => True) fun _ _ _ h =>
  ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
/-- The slot has been erased when it is reached. -/
def slotJ : Joint last := factWith anyJ [(0x23, .set [0])]
theorem slot_eff {a b : Ram} (h : slotJ.eff a b) : b 0x23 = 0 := by
  obtain ⟨d, k⟩ : Did anyFam a b ∧ ∀ d ∈ ([(0x23, .set [0])] : Cells), d.2.mem (a d.1) = true := h
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  rw [same 0x23 (by decide) (by decide)]
  simpa [VS.mem] using k _ (List.mem_singleton.2 rfl)
def sixJs : List (Station last) :=
  [(.opt, lastHurts.powerJ, powerM), (.opt, lastHurts.forceJ, killM), (.opt, slotJ, zeroM), (.must, loadS, bothM)]
/-- From the sixth turn on, with a power-up in the sixth slot, the goombas being far. -/
def sixOk : Bool := last.tripOk (freshR ++ "splitcr 1b 8000 ffff\nsplitcr 14 8000 ffff\n") none none powerM (cuts2 sixJs) [calmBox upC] []

set_option maxRecDepth 100000 in
theorem six_ok : sixOk = true := by native_decide

end Smb.Level.Surface.Purse

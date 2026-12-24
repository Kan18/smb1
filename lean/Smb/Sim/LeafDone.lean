import Smb.Sim.LeafLift

/-!
# The leaves as discharged `Hyps` fields

Each `done_*` has the type of a `Hyps` field (with `F.star = id`, the star-palette segment being identity on the
model), from `stage_of_spec` and the leaf's check. What remains of each is `LeafPre Inv spec` and
`LeafKeeps Inv spec`: RAM-only facts about the run invariant.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play

theorem facts_initScroll : spec_initScroll.mcellOk = true ∧ spec_initScroll.frameOut = true ∧ spec_initScroll.domOut = true ∧
    spec_initScroll.regsTop = true := by native_decide

theorem done_initScroll {Inv : Ram → Prop} (hP : LeafPre Inv spec_initScroll) (hK : LeafKeeps Inv spec_initScroll) :
    ∀ r, StSeg Inv r 0x80AB 0xFC r 0x80AE 0xFC :=
  stage_of_spec spec_initScroll check_initScroll facts_initScroll.1 facts_initScroll.2.1 facts_initScroll.2.2.1 facts_initScroll.2.2.2 hP hK

theorem facts_updateScreen_spikeEmpty : spec_updateScreen_spikeEmpty.mcellOk = true ∧ spec_updateScreen_spikeEmpty.frameOut = true ∧ spec_updateScreen_spikeEmpty.domOut = true ∧
    spec_updateScreen_spikeEmpty.regsTop = true := by native_decide

theorem done_updateScreen {I I' : Ram → Prop} (hP : LeafPre I spec_updateScreen_spikeEmpty)
    (hK : LeafKeeps2 I I' spec_updateScreen_spikeEmpty) :
    ∀ r, StSeg2 I I' r 0x80C3 0xFC r 0x80C6 0xFC :=
  stage_of_spec2 spec_updateScreen_spikeEmpty check_updateScreen_spikeEmpty facts_updateScreen_spikeEmpty.1
    facts_updateScreen_spikeEmpty.2.1 facts_updateScreen_spikeEmpty.2.2.1 facts_updateScreen_spikeEmpty.2.2.2 hP hK

theorem facts_topScore : spec_topScore.mcellOk = true ∧ spec_topScore.frameOut = true ∧ spec_topScore.domOut = true ∧
    spec_topScore.regsTop = true := by native_decide

theorem done_topScore {Inv : Ram → Prop} (hP : LeafPre Inv spec_topScore) (hK : LeafKeeps Inv spec_topScore) :
    ∀ r, StSeg Inv r 0x80ED 0xFC r 0x80F0 0xFC :=
  stage_of_spec spec_topScore check_topScore facts_topScore.1 facts_topScore.2.1 facts_topScore.2.2.1 facts_topScore.2.2.2 hP hK

theorem facts_fireball : spec_fireball.mcellOk = true ∧ spec_fireball.frameOut = true ∧ spec_fireball.domOut = true ∧
    spec_fireball.regsTop = true := by native_decide

theorem done_fireball {Inv : Ram → Prop} (hP : LeafPre Inv spec_fireball) (hK : LeafKeeps Inv spec_fireball) :
    ∀ r, StSeg Inv r 0xAEFE 0xF9 r 0xAF01 0xF9 :=
  stage_of_spec spec_fireball check_fireball facts_fireball.1 facts_fireball.2.1 facts_fireball.2.2.1 facts_fireball.2.2.2 hP hK

theorem facts_blockMT : spec_blockMT.mcellOk = true ∧ spec_blockMT.frameOut = true ∧ spec_blockMT.domOut = true ∧
    spec_blockMT.regsTop = true := by native_decide

theorem done_blockMT {Inv : Ram → Prop} (hP : LeafPre Inv spec_blockMT) (hK : LeafKeeps Inv spec_blockMT) :
    ∀ r, StSeg Inv r 0xAF19 0xF9 r 0xAF1C 0xF9 :=
  stage_of_spec spec_blockMT check_blockMT facts_blockMT.1 facts_blockMT.2.1 facts_blockMT.2.2.1 facts_blockMT.2.2.2 hP hK

theorem facts_miscCore : spec_miscCore.mcellOk = true ∧ spec_miscCore.frameOut = true ∧ spec_miscCore.domOut = true ∧
    spec_miscCore.regsTop = true := by native_decide

theorem done_misc {Inv : Ram → Prop} (hP : LeafPre Inv spec_miscCore) (hK : LeafKeeps Inv spec_miscCore) :
    ∀ r, StSeg Inv r 0xAF29 0xF9 r 0xAF2C 0xF9 :=
  stage_of_spec spec_miscCore check_miscCore facts_miscCore.1 facts_miscCore.2.1 facts_miscCore.2.2.1 facts_miscCore.2.2.2 hP hK

theorem facts_cannons : spec_cannons.mcellOk = true ∧ spec_cannons.frameOut = true ∧ spec_cannons.domOut = true ∧
    spec_cannons.regsTop = true := by native_decide

theorem done_cannons {Inv : Ram → Prop} (hP : LeafPre Inv spec_cannons) (hK : LeafKeeps Inv spec_cannons) :
    ∀ r, StSeg Inv r 0xAF2C 0xF9 r 0xAF2F 0xF9 :=
  stage_of_spec spec_cannons check_cannons facts_cannons.1 facts_cannons.2.1 facts_cannons.2.2.1 facts_cannons.2.2.2 hP hK

theorem facts_whirl : spec_whirl.mcellOk = true ∧ spec_whirl.frameOut = true ∧ spec_whirl.domOut = true ∧
    spec_whirl.regsTop = true := by native_decide

theorem done_whirl {Inv : Ram → Prop} (hP : LeafPre Inv spec_whirl) (hK : LeafKeeps Inv spec_whirl) :
    ∀ r, StSeg Inv r 0xAF2F 0xF9 r 0xAF32 0xF9 :=
  stage_of_spec spec_whirl check_whirl facts_whirl.1 facts_whirl.2.1 facts_whirl.2.2.1 facts_whirl.2.2.2 hP hK

theorem facts_flagpole : spec_flagpole.mcellOk = true ∧ spec_flagpole.frameOut = true ∧ spec_flagpole.domOut = true ∧
    spec_flagpole.regsTop = true := by native_decide

theorem done_flagpole {Inv : Ram → Prop} (hP : LeafPre Inv spec_flagpole) (hK : LeafKeeps Inv spec_flagpole) :
    ∀ r, StSeg Inv r 0xAF32 0xF9 r 0xAF35 0xF9 :=
  stage_of_spec spec_flagpole check_flagpole facts_flagpole.1 facts_flagpole.2.1 facts_flagpole.2.2.1 facts_flagpole.2.2.2 hP hK

theorem facts_colorRot : spec_colorRot.mcellOk = true ∧ spec_colorRot.frameOut = true ∧ spec_colorRot.domOut = true ∧
    spec_colorRot.regsTop = true := by native_decide

theorem done_colorRot {Inv : Ram → Prop} (hP : LeafPre Inv spec_colorRot) (hK : LeafKeeps Inv spec_colorRot) :
    ∀ r, StSeg Inv r 0xAF38 0xF9 r 0xAF3B 0xF9 :=
  stage_of_spec spec_colorRot check_colorRot facts_colorRot.1 facts_colorRot.2.1 facts_colorRot.2.2.1 facts_colorRot.2.2.2 hP hK

theorem facts_bbox : spec_bbox.mcellOk = true ∧ spec_bbox.frameOut = true ∧ spec_bbox.domOut = true ∧
    spec_bbox.regsTop = true := by native_decide

theorem done_bbox {Inv : Ram → Prop} (hP : LeafPre Inv spec_bbox) (hK : LeafKeeps Inv spec_bbox) :
    ∀ r, StSeg Inv r 0xB155 0xF7 r 0xB15A 0xF7 :=
  stage_of_spec spec_bbox check_bbox facts_bbox.1 facts_bbox.2.1 facts_bbox.2.2.1 facts_bbox.2.2.2 hP hK

theorem facts_blockObjs : spec_blockObjs.mcellOk = true ∧ spec_blockObjs.frameOut = true ∧ spec_blockObjs.domOut = true ∧
    spec_blockObjs.regsTop = true := by native_decide

theorem done_blockObj {Inv : Ram → Prop} (hP : LeafPre Inv spec_blockObjs) (hK : LeafKeeps Inv spec_blockObjs) :
    ∀ r, StSeg Inv r 0xAF1C 0xF9 r 0xAF29 0xF9 :=
  stage_of_spec spec_blockObjs check_blockObjs facts_blockObjs.1 facts_blockObjs.2.1 facts_blockObjs.2.2.1 facts_blockObjs.2.2.2 hP hK

theorem facts_starPal : spec_starPal.mcellOk = true ∧ spec_starPal.frameOut = true ∧ spec_starPal.domOut = true ∧
    spec_starPal.regsTop = true := by native_decide

theorem done_star {Inv : Ram → Prop} (hP : LeafPre Inv spec_starPal) (hK : LeafKeeps Inv spec_starPal) :
    ∀ r, StSeg Inv r 0xAF3B 0xF9 r 0xAF67 0xF9 :=
  stage_of_spec spec_starPal check_starPal facts_starPal.1 facts_starPal.2.1 facts_starPal.2.2.1 facts_starPal.2.2.2 hP hK

/-- `colorRot`'s entry condition holds of every RAM. -/
theorem pre_colorRot (Inv : Ram → Prop) : LeafPre Inv spec_colorRot := fun x _ => colorRot_P x

end Smb.Sim

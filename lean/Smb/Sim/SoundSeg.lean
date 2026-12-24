import Smb.Sim.LeafLift
import Smb.Sim.Leaf.SoundM

/-!
# L2 `SoundEngine` (`leaf_sound`) as a staged segment

`done_sound` has the type of the `sound` field of `Hyps`: `stage_of_spec` with the check (`check_sound`, about
34 minutes of `native_decide`, built in `Smb.Sim.Leaf.Sound`) and its footprint check (`sound_avoids_M`). What
remains are the RAM-only facts `LeafPre Inv spec_sound` and `LeafKeeps Inv spec_sound`; for the spike they hold
because `spec_sound` is one of the specs of `InvS` (`Smb.Sim.SpikeInv`).
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play

theorem facts_sound : spec_sound.frameOut = true ∧ spec_sound.domOut = true ∧ spec_sound.regsTop = true := by
  native_decide

theorem done_sound {Inv : Ram → Prop} (hP : LeafPre Inv spec_sound) (hK : LeafKeeps Inv spec_sound) :
    ∀ r, StSeg Inv r 0x80E4 0xFC r 0x80E7 0xFC :=
  stage_of_spec spec_sound check_sound sound_avoids_M facts_sound.1 facts_sound.2.1 facts_sound.2.2 hP hK

end Smb.Sim

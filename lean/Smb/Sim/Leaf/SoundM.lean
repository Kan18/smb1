import Smb.Sim.Leaf.Sound
import Smb.Sim.Leaf.StageForm

/-! L2's footprint and stack area avoid `Mcell` (kept apart from `Sound.lean`, whose check takes ~34 min). -/
namespace Smb.Sim.Leaf

theorem sound_avoids_M : spec_sound.mcellOk = true := by native_decide

end Smb.Sim.Leaf

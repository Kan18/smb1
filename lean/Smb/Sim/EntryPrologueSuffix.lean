import Smb.Sim.RomLeafDone

namespace Smb.Sim.EntryPrologue
open Smb.Model.Play Smb.Sim.Leaf

/-- The remainder of sh1 after the store disabling NMIs. Its original RAM
precondition, footprint, and postcondition are shared with sh1. -/
def suffixSpec : Spec := { spec_sh1 with
  site := 0x808F
  text := spec_sh1.text.replace "entry 8082 FC" "entry 808F FC"
  dom := spec_sh1.dom.drop 5 }

theorem suffixChecked : suffixSpec.check = true := by native_decide

private theorem prot_eq : suffixSpec.cfg.prot = spec_sh1.cfg.prot := by native_decide

private theorem footprint_eq (a : UInt16) : suffixSpec.F a = spec_sh1.F a := by
  unfold Spec.F Smb.Abs.Config.C.protFn
  rw [prot_eq]
  rfl

theorem suffix {I : Ram → Prop} (hP : LeafPre I spec_sh1) (hK : LeafKeeps I spec_sh1)
    (r : Ram) : StSeg I r 0x808F 0xFC r 0x80AB 0xFC := by
  apply stage_of_spec suffixSpec suffixChecked (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) hP _ r
  intro x y hx hq hf
  exact hK x y hx hq (fun a ha hF hs => hf a ha ((footprint_eq a).trans hF) hs)

#print axioms suffix
end Smb.Sim.EntryPrologue

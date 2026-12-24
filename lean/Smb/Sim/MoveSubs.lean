import Smb.Sim.Dispatch
import Smb.Sim.OnGroundSeg

/-!
# Composing across the `JumpEngine` dispatch: `$B33E` → `OnGroundStateSub` → its `rts`

`dispOnGround_seg` (state 0) and `onGround_seg` chained by `seg_comp`; the RAM is the model's
`onGroundApply` after `ClimbSideTimer := $18`, by `agree_comp` and `onGroundApply_respects` — no routine body
is unfolded.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

theorem onGroundApply_respects : Respects Junk onGroundApply := by
  intro r r' h
  have e0C : r 0x0C = r' 0x0C := h 0x0C (by simp [Junk])
  have h1 := animApply_respects r r' h
  have h2 : Agree Junk (if r' 0x0C = 0 then animApply r else (animApply r).set 0x33 (r' 0x0C))
      (if r' 0x0C = 0 then animApply r' else (animApply r').set 0x33 (r' 0x0C)) := by
    split
    · exact h1
    · exact h1.set _ _
  have h3 := fricApply_respects (r' 0x0C) _ _ h2
  have h4 := mphApply_respects _ _ h3
  unfold onGroundApply
  simp only [e0C]
  rw [mphOf_respects h3]
  exact h4.set _ _

theorem tabD0_B36C : (tabD0.at 0xB36C).isEmpty = true := by native_decide

theorem moveGround_seg :
    SegOk (fun c => At 0xB33E 0xF5 c ∧ c.p.ram 0x70B = 0 ∧ c.p.ram 0x1D = 0)
      (fun a => !(tabD0.at a).isEmpty || a == 0xB35A || !(tabOG.at a).isEmpty) 0xB36C
      (fun c c' => At 0xB36C 0xF5 c' ∧ Agree Junk c'.p.ram (onGroundApply (Ram.set c.p.ram 0x789 0x18)) ∧
        Above 0xF5 c.p.ram c'.p.ram) := by
  refine seg_mono (seg_comp dispOnGround_seg onGround_seg (fun _ _ _ h => h.1) (by simp [tabD0_B36C]) (by decide))
    (fun _ h => h) ?_
  rintro c c'' _ ⟨c', ⟨_, h1, b1⟩, h2, h3, b2⟩
  exact ⟨h2, agree_comp (f := fun r => Ram.set r 0x789 0x18) onGroundApply_respects h1 h3, b1.trans b2⟩

end Smb.Sim

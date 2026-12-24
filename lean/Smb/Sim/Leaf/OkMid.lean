import Smb.Sim.Leaf.OkMidDefs

namespace Smb.Sim.Leaf.Ok

/-- The two screen-edge bytes, setup placement and the two signed distance bounds. -/
theorem page_iff_parts (r : Ram) :
    c_page r = true ↔ pageEdgeHi r = true ∧ pageEdgeLo r = true ∧ pageSetup r = true ∧
      pageLower r = true ∧ pageUpper r = true := by
  simp only [c_page, pageEdgeHi, pageEdgeLo, pageSetup, pageLower, pageUpper,
    Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_and_left]

def PageDistance (r : Ram) : Prop := pageLower r = true ∧ pageUpper r = true

/-- At a play entry the demo and title-copy obligations follow from play and uploadMode. -/
theorem okRam_iff_playMid {dp : DemoP} {r : Ram} (hp : d_play r = true) :
    OkRam dp r ↔ OkPlayMid r ∧ PageDistance r := by
  have hm : d_mo r = 1 := by
    have h := (Bool.and_eq_true_iff.mp hp).1
    exact beq_iff_eq.mp h
  have hd : c_demoT dp r = true := by simp [c_demoT, hm]
  have ht (hu : c_uploadMode r = true) : c_titleWalk r = true := by
    by_cases h : rd r 1907 = 5
    · simp [c_uploadMode, hp, h] at hu
    · simp [c_titleWalk, d_titleCopy, h]
  constructor
  · intro h
    simp only [OkRam, okRamB, Bool.and_eq_true, page_iff_parts] at h
    simp only [OkPlayMid, PageDistance, h, and_self]
  · rintro ⟨h, lower, upper⟩
    simp only [OkPlayMid] at h
    have hu : c_uploadMode r = true := by simp only [h]
    simp only [OkRam, okRamB, Bool.and_eq_true, page_iff_parts, h, lower, upper, hd, ht hu, and_self]

end Smb.Sim.Leaf.Ok

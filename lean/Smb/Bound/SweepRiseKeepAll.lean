import Smb.Bound.SweepRiseDigit80
import Smb.Bound.SweepRiseDigit81
import Smb.Bound.SweepRiseDigit82
import Smb.Bound.SweepRiseDigit83
import Smb.Bound.SweepRiseDigit84
import Smb.Bound.SweepRiseDigit90
import Smb.Bound.SweepRiseDigit91
import Smb.Bound.SweepRiseDigit92
import Smb.Bound.SweepRiseDigit93
import Smb.Bound.SweepRiseDigit94
import Smb.Bound.SweepRiseDigitA0
import Smb.Bound.SweepRiseDigitA1
import Smb.Bound.SweepRiseDigitA2
import Smb.Bound.SweepRiseDigitA3
import Smb.Bound.SweepRiseDigitA4
import Smb.Bound.SweepRisePlay0
import Smb.Bound.SweepRisePlay1
import Smb.Bound.SweepRisePlay2

namespace Smb.Bound.Sweep.Rise

theorem digits_stay {a : UInt16} (ha : a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16)) {i : Nat} (hi : i < 5) : digitStays a i = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl
  · exact digit80
  · exact digit81
  · exact digit82
  · exact digit83
  · exact digit84
  · exact digit90
  · exact digit91
  · exact digit92
  · exact digit93
  · exact digit94
  · exact digitA0
  · exact digitA1
  · exact digitA2
  · exact digitA3
  · exact digitA4

theorem up_count : (base.filter goesUp).length = 480 := by native_decide

theorem play_stays : ∀ r ∈ base.filter goesUp, stayOk [(0x772, .set [3])] r.2 = true := by
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hr
  have lt := hm
  rw [up_count] at lt
  have go {k : Nat} (h : playStays k 160 = true) (h1 : k ≤ m) (h2 : m < k + 160) : stayOk [(0x772, .set [3])] ((base.filter goesUp)[m]).2 = true := by
    refine List.all_eq_true.1 h _ (List.mem_iff_getElem.2 ⟨m - k, ?_, ?_⟩)
    · simp only [List.length_take, List.length_drop, up_count]; omega
    · simp [Nat.add_sub_cancel' h1]
  have : (0 ≤ m ∧ m < 160) ∨ (160 ≤ m ∧ m < 320) ∨ (320 ≤ m ∧ m < 480) := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact go play0 h1 h2
  · exact go play1 h1 h2
  · exact go play2 h1 h2

#print axioms digits_stay
#print axioms play_stays

end Smb.Bound.Sweep.Rise

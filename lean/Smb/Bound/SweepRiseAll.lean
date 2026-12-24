import Smb.Bound.SweepRise00A
import Smb.Bound.SweepRise00B
import Smb.Bound.SweepRise00C
import Smb.Bound.SweepRise01A
import Smb.Bound.SweepRise01B
import Smb.Bound.SweepRise01C
import Smb.Bound.SweepRise02A
import Smb.Bound.SweepRise02B
import Smb.Bound.SweepRise02C
import Smb.Bound.SweepRise10A
import Smb.Bound.SweepRise10B
import Smb.Bound.SweepRise10C
import Smb.Bound.SweepRise11A
import Smb.Bound.SweepRise11B
import Smb.Bound.SweepRise11C
import Smb.Bound.SweepRise12A
import Smb.Bound.SweepRise12B
import Smb.Bound.SweepRise12C
import Std.Tactic.BVDecide

namespace Smb.Bound.Sweep.Rise

theorem count : base.length = 579 := by native_decide

theorem join {i j k : Nat} {v w : UInt8} (all : i + j + k = 579) (a : riseOk arrival base 0 i v w = true) (b : riseOk arrival base i j v w = true)
    (c : riseOk arrival base (i + j) k v w = true) : (sizedRows v w base).all (riseRowOk (sized v w arrival) (sizedRows v w base)) = true := by
  have len : (sizedRows v w base).length = 579 := by simp [sizedRows, count]
  simp only [riseOk, List.all_eq_true] at a b c
  refine List.all_eq_true.2 fun r hr => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [len] at hm
  have go {s t : Nat} (h1 : s ≤ m) (h2 : m < s + t) : (sizedRows v w base)[m] ∈ ((sizedRows v w base).drop s).take t :=
    List.mem_iff_getElem.2 ⟨m - s, by simp [len]; omega, by simp [Nat.add_sub_cancel' h1]⟩
  by_cases h1 : m < i
  · exact a _ (go (Nat.zero_le _) (by omega))
  by_cases h2 : m < i + j
  · exact b _ (go (by omega) h2)
  · exact c _ (go (by omega) (by omega))

theorem valid {v w : UInt8} (hv : v < 2) (hw : w < 3) : exitOk arrival base 122 v w = true ∧
    (sizedRows v w base).all (riseRowOk (sized v w arrival) (sizedRows v w base)) = true := by
  have a : v = 0 ∨ v = 1 := by revert hv; bv_decide
  have b : w = 0 ∨ w = 1 ∨ w = 2 := by revert hw; bv_decide
  rcases a with rfl | rfl <;> rcases b with rfl | rfl | rfl
  · exact ⟨first00, join (by decide) checked00A checked00B checked00C⟩
  · exact ⟨first01, join (by decide) checked01A checked01B checked01C⟩
  · exact ⟨first02, join (by decide) checked02A checked02B checked02C⟩
  · exact ⟨first10, join (by decide) checked10A checked10B checked10C⟩
  · exact ⟨first11, join (by decide) checked11A checked11B checked11C⟩
  · exact ⟨first12, join (by decide) checked12A checked12B checked12C⟩

#print axioms valid

end Smb.Bound.Sweep.Rise

import Smb.Level.Play.EndingCuts

/-! # The loader while there is no star flag: which of the cases of `earlyFam` it is -/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem first_free (p : Slot → UInt8) : ∃ k : Slot, (∀ j, j < k → p j ≠ 0) ∧ (k.val = 5 ∨ p k = 0) := by
  by_cases h0 : p 0 = 0
  · exact ⟨0, fun j h => absurd h (Fin.not_lt_zero j), .inr h0⟩
  by_cases h1 : p 1 = 0
  · exact ⟨1, fun j h => by rw [(by decide : ∀ j : Fin 6, j < 1 → j = 0) j h]; exact h0, .inr h1⟩
  by_cases h2 : p 2 = 0
  · exact ⟨2, fun j h => by rcases (by decide : ∀ j : Fin 6, j < 2 → j = 0 ∨ j = 1) j h with rfl | rfl <;> assumption, .inr h2⟩
  by_cases h3 : p 3 = 0
  · exact ⟨3, fun j h => by rcases (by decide : ∀ j : Fin 6, j < 3 → j = 0 ∨ j = 1 ∨ j = 2) j h with rfl | rfl | rfl <;> assumption, .inr h3⟩
  by_cases h4 : p 4 = 0
  · exact ⟨4, fun j h => by rcases (by decide : ∀ j : Fin 6, j < 4 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j h with rfl | rfl | rfl | rfl <;> assumption, .inr h4⟩
  exact ⟨5, fun j h => by rcases (by decide : ∀ j : Fin 6, j < 5 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) j h with rfl | rfl | rfl | rfl | rfl <;> assumption, .inl rfl⟩

theorem on_bound : (allSlots.all fun j => j.val == 5 || (gAt passing.G (onOf j)).sub (.set [0, 1])) = true := by native_decide
theorem on_one {r : Ram} (m : passing.Mem r) {j k : Slot} (h : j < k) (h0 : r (onOf j) ≠ 0) : r (onOf j) = 1 := by
  have := List.all_eq_true.1 on_bound j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  have := VS.sub_sound (this.resolve_left (by have : j.val < k.val := h; have := k.isLt; omega)) (m.glob (onOf j))
  simpa [VS.mem, h0] using this

/-- The loader while there is no star flag. -/
def earlyJoint : Joint passing :=
  stretchJoint passing early_ok (loadWrites ++ slotWrites) (sixth ++ none2) [none2, next6] (by native_decide) (by decide)
    (fun _ => True) fun r m _ h => by
      have h2 : (VS.set [0]).mem (r 0x340) = true := h (0x340, .set [0]) (by simp [none2])
      have h6 : (tame 5).mem (r 0x1B) = true := h (0x1B, tame 5) (by simp [sixth])
      by_cases a : r 0x72F = 0x60
      · by_cases b : r 0x732 = 2
        · by_cases c : r 0x71F = 0
          · -- the first free slot
            have ex := first_free fun j => r (onOf j)
            obtain ⟨k, hj, hk⟩ := ex
            refine ⟨flagFam k, by simp [earlyFam, allSlots], _, List.mem_singleton.2 rfl, fun d hd => ?_⟩
            simp only [flagPre, none2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter,
              decide_eq_true_eq] at hd
            rcases hd with ((⟨j, ⟨_, hlt⟩, rfl⟩ | hd) | rfl) | rfl | rfl | rfl
            · simp [VS.mem, on_one m hlt (hj j hlt)]
            · split at hd
              · cases hd
              · rename_i h5
                rw [List.mem_singleton.1 hd]; simpa [VS.mem] using hk.resolve_left h5
            · exact h2
            · simp [VS.mem, c]
            · simp [VS.mem, a]
            · simp [VS.mem, b]
          · refine ⟨restFam, by simp [earlyFam], _, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩
            simp only [none2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl
            · exact h2
            · exact notIn_mem.2 (by simpa using c)
            · simp [VS.mem, a]
            · simp [VS.mem, b]
        · refine ⟨restFam, by simp [earlyFam], _, List.mem_cons_self, fun d hd => ?_⟩
          simp only [none2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · exact h2
          · simp [VS.mem, a]
          · exact notIn_mem.2 (by simpa using b)
      · refine ⟨poleFam, by simp [earlyFam], _, List.mem_singleton.2 rfl, fun d hd => ?_⟩
        simp only [none2, sixth, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact h6
        · exact h2
        · exact notIn_mem.2 (by simpa using a)

#print axioms earlyJoint
end Smb.Level.Play

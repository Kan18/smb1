import Smb.Sim.RoutOneTwoSide

/-!
Level-independent consequences for the same functions used at dispatch.
The timer argument follows the pre-decrement count in old PipeTransCount,
including wraparound from a stale zero. These are per-update facts only.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play Smb.Exec.Game

/-- Vine dispatch needs the controller only on the climbing branch and
only at the forced input. The ordinary Hyps specialization is done_rout1. -/
theorem vine_run {I : Ram → Prop} {F : Fns} (r : Ram) (he : r 14 = 1)
    (hp : FnKeeps I vinePre) (hx : FnKeeps I vineExit)
    (hc : ¬ (r 0xB5 = 0 ∧ r 0xCE < 0xE4) →
      RunC (Stage I (vinePre r) 0xB0E9 0xF7) VC 0xAEF6
        (Stage I (ctrlPart F (vinePre r)) 0xAEF6 0xF9)) :
    RunC (Stage I r 0xB04A 0xF7) VR 0xAEF6 (Stage I (vineApply F r) 0xAEF6 0xF9) := by
  unfold vineApply
  split
  next h => exact (Run.toC (RoutOneTwo.vine_end hx r he h)).dom (by decide)
  next h => exact ((Run.toC (RoutOneTwo.vine_rise hp r he h)).then (hc h)).dom (by decide)

theorem vine_ready (F : Fns) (r : Ram) (hy : r 0xB5 = 0 ∧ r 0xCE < 0xE4) :
    vineApply F r 0x752 = 2 ∧ vineApply F r 0x772 = 0 ∧
    vineApply F r 0x722 = 0 ∧ vineApply F r 0x774 = r 0x774 + 1 := by
  simp [vineApply,hy,vineExit,chgAreaMode,Ram.set]

/-- Number of decrements to the next zero, including the triggering update. -/
def pipeTicks (t : UInt8) : Nat := if t = 0 then 256 else t.toNat

theorem pipe_decrement (t : UInt8) (h : t ≠ 1) : pipeTicks (t - 1) + 1 = pipeTicks t := by
  have hne : t - 1 ≠ 0 := by revert h; bv_decide
  unfold pipeTicks
  rw [ite_eq_right hne]
  by_cases hz : t = 0
  · subst t; decide
  rw [ite_eq_right hz]
  have ht : 1 ≤ t.toNat := UInt8.le_iff_toNat_le.mp (show (1 : UInt8) ≤ t by revert hz; bv_decide)
  have hu := UInt8.toNat_lt t
  simp only [UInt8.toNat_sub,UInt8.reduceToNat]
  omega

theorem pipe_countdown (mode : UInt8) (r : Ram) :
    let u := chgAreaPipe mode r
    u 0x6DE = r 0x6DE - 1 ∧
    (r 0x6DE = 1 → u 0x752 = mode ∧ u 0x772 = 0 ∧ u 0x722 = 0 ∧ u 0x774 = r 0x774 + 1) ∧
    (r 0x6DE ≠ 1 → pipeTicks (u 0x6DE) + 1 = pipeTicks (r 0x6DE) ∧
      ∀ i, i ≠ 0x6DE → u i = r i) := by
  have hz : r 0x6DE - 1 = 0 ↔ r 0x6DE = 1 := by bv_decide
  by_cases h : r 0x6DE = 1
  · simp [chgAreaPipe,chgAreaMode,Ram.set,h]
  · simp only [chgAreaPipe,hz,h,ite_false]
    exact ⟨rfl,fun e => False.elim e,fun _ => ⟨pipe_decrement _ h,fun i hi => by simp [Ram.set,hi]⟩⟩

/-- No assumption on the timer set at contact. Its preservation across the
controller is a separate input, so this result also applies to stale timers. -/
theorem side_countdown (F : Fns) (r : Ram)
    (keep : ctrlPart F (sidePre r) 0x6DE = r 0x6DE) :
    let u := sideExitPipeEntry F r
    u 0x6DE = r 0x6DE - 1 ∧
    (r 0x6DE = 1 → u 0x752 = 2 ∧ u 0x772 = 0) ∧
    (r 0x6DE ≠ 1 → pipeTicks (u 0x6DE) + 1 = pipeTicks (r 0x6DE)) := by
  have h := pipe_countdown 2 (ctrlPart F (sidePre r))
  dsimp only at h
  rw [keep] at h
  exact ⟨h.1,fun e => ⟨(h.2.1 e).1,(h.2.1 e).2.1⟩,fun e => (h.2.2 e).1⟩

#print axioms vine_run
#print axioms vine_ready
#print axioms pipe_countdown
#print axioms side_countdown
end Smb.Sim

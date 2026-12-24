import Smb.Hardware.TapeStep
import Smb.Plan.Interface
import Smb.Level.Spec

/-!
# What the relation carries across

For an NES state and a `Mach Tape` state related by `TRel`:

* the goal's `left` and `cleanAt` on the NES are `leftRam` and `cleanRam` on the `Mach`;
* a CPU-side fault recorded by `Watch` has set `p.bad`, so a run whose `bad` stays clear trips
  no guard (`fault_false`).

With `TapeSim.run_sim` this gives the two frame-boundary facts of the slice: at a boundary
inside a handler run, `NoOverflow`'s `cleanAt` on the NES is `Clean` for the prefix, and `left`
on the NES is `leftRam` at that instruction of the prefix.
-/
namespace Smb.Hardware
open Smb Smb.Plan Smb.Goal

theorem byte_eq {o : Obs} {t : Mach Tape} (hr : TRel o t) (a : UInt16) (ha : a < 0x800) :
    byte o.w.nes a.toNat = t.p.ram a := by
  have h := hr.ram a
  have e : a &&& 0x7FF = a := by bv_decide
  rw [e] at h
  exact h

theorem left_eq {o : Obs} {t : Mach Tape} (hr : TRel o t) : left o.w.nes = leftRam t.p.ram := by
  unfold left inGame leftRam
  rw [show (0x770 : Nat) = (0x770 : UInt16).toNat from rfl, show (0x75F : Nat) = (0x75F : UInt16).toNat from rfl,
    show (0x75C : Nat) = (0x75C : UInt16).toNat from rfl, byte_eq hr _ (by decide), byte_eq hr _ (by decide),
    byte_eq hr _ (by decide)]

theorem cleanAt_eq {o : Obs} {t : Mach Tape} (hr : TRel o t) : cleanAt o.w.nes = cleanRam t.p.ram := by
  unfold cleanAt inPlay inGame cleanRam
  rw [show (0x770 : Nat) = (0x770 : UInt16).toNat from rfl, show (0x772 : Nat) = (0x772 : UInt16).toNat from rfl,
    show (0x300 : Nat) = (0x300 : UInt16).toNat from rfl, show (0x340 : Nat) = (0x340 : UInt16).toNat from rfl,
    byte_eq hr _ (by decide), byte_eq hr _ (by decide), byte_eq hr _ (by decide), byte_eq hr _ (by decide)]

/-- A `Spec`'s two predicates on the NES are the ones on the `Mach`. -/
theorem outN_eq (S : Smb.Level.Spec) {o : Obs} {t : Mach Tape} (hr : TRel o t) : S.outN o.w.nes = S.out t.p.ram :=
  S.out_congr _ _ fun a ha => by
    have e : a &&& 0x7FF = a := by have := ha.1; bv_decide
    have h := hr.ram a
    rw [e] at h
    show byte o.w.nes (a &&& 0x7FF).toNat = _
    rw [e]; exact h

theorem okN_eq (S : Smb.Level.Spec) {o : Obs} {t : Mach Tape} (hr : TRel o t) : S.okN o.w.nes = S.ok t.p.ram :=
  S.ok_congr _ _ fun a ha => by
    have e : a &&& 0x7FF = a := by have := ha.1; bv_decide
    have h := hr.ram a
    rw [e] at h
    show byte o.w.nes (a &&& 0x7FF).toNat = _
    rw [e]; exact h

theorem fault_false {o : Obs} {t : Mach Tape} (hr : TRel o t) (h : t.p.bad = false) : o.w.fault = false := by
  cases e : o.w.fault
  · rfl
  · rw [hr.fault e] at h; cases h

/-- **Slice, frame boundary.** Inside a run that the tape follows, the NES's `cleanAt` at each of
the first `k` instructions gives `Clean k`, and `left` on the NES after instruction `j` is
`leftRam` there. -/
theorem clean_of_nes (o : Obs) (t : Mach Tape) (k : Nat)
    (hrel : ∀ j, j ≤ k → TRel (TapeSim.obsRun j o) (Mach.run j t))
    (hc : ∀ j, j ≤ k → cleanAt (TapeSim.obsRun j o).w.nes = true) : t.Clean k := fun j hj => by
  rw [← cleanAt_eq (hrel j hj)]; exact hc j hj

theorem leftRam_of_nes (o : Obs) (t : Mach Tape) (j : Nat)
    (hrel : TRel (TapeSim.obsRun j o) (Mach.run j t)) (hl : left (TapeSim.obsRun j o).w.nes = true) :
    leftRam (Mach.run j t).p.ram = true := by
  rw [← left_eq hrel]; exact hl

end Smb.Hardware

import Smb.Sim.Bgc.Plain
import Smb.Sim.Bgc.Seg

/-!
# Bgc step (d): `BgcPost Inv r (bgcApply r)` for `bgcOk r`

`bgcPost_ok`: `bgc_plain` (the `Plain` run `$B15A` → `$B15D`) through `post_of_call` gives the `Mach` state at the
first visit to `$B15D`; from it the `Stage` at `$B15D`:

* `here`: PC, `S = $F7`, the I flag from `bgc_plain`; ROM, not `bad`, NMIs off from `EndOk`.
* `agree`: on `Mcell` the RAM is `bgcApply` of the machine's RAM (`Mcell` is off `bgcOut`), which agrees with
  `bgcApply r` by `bgcApply_agree`.
* `frm`: the frame at `$F7` (`$1F8–$1FB`) is off `bgcOut` and off `bgcW`, so unchanged.
* `inv`: the hypothesis `BgcKeeps Inv` (below).

Facts used from the invariant: `$754 ≤ 1` (`h754`, for `bgcOk_agree`/`bgcApply_agree` and `bgc_plain`), and
`BgcKeeps`. The I flag, ROM and `S` come from `Stage`'s `At`, not from `Inv`. `bgcOut` is not narrowed: it is
inside `Junk ∪ Free` already (`bgcOut_junk_free`), and the `Stage` relation (`AgreeM`) only reads `Mcell`.
-/
namespace Smb.Sim.Bgc
open Smb Smb.Abs Smb.Plan Smb.Sim Smb.Model.Play

/-- The invariant survives `PlayerBGCollision` on the covered paths: the RAM after equals `bgcApply` of the RAM
before outside `bgcOut` (`$00–$07`, `$1E0–$1F7`, `$EB`, `$FE`, `$FF`). -/
def BgcKeeps (Inv : Ram → Prop) : Prop :=
  ∀ x y, Inv x → bgcOk x = true → (∀ i, bgcOut i = false → y i = bgcApply x i) → Inv y

/-- `bgcOut` is scratch in the sense of `Stage.lean`: `Junk` or `Free`. -/
theorem bgcOut_junk_free {i : UInt16} (h : bgcOut i = true) : Junk i ∨ Free i = true := by
  simp only [bgcOut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [Junk, Free, Bool.or_eq_true, beq_iff_eq]
  rcases h with (((h | ⟨h1, h2⟩) | h) | h) | h
  · left; left; exact Nat.lt_of_le_of_lt (UInt16.le_iff_toNat_le.mp h) (by decide) |> fun h' =>
      UInt16.lt_iff_toNat_lt.mpr h'
  · left; right; exact ⟨Nat.le_trans (by decide) (UInt16.le_iff_toNat_le.mp h1) |> UInt16.le_iff_toNat_le.mpr,
      Nat.le_trans (UInt16.le_iff_toNat_le.mp h2) (by decide) |> UInt16.le_iff_toNat_le.mpr⟩
  · right; left; left; exact h
  · right; left; right; exact h
  · right; right; exact h

/-- **Step (d).** -/
theorem bgcPost_ok {Inv : Ram → Prop} (h754 : ∀ x, Inv x → x 0x754 ≤ 1) (hK : BgcKeeps Inv) {r : Ram}
    (hok : bgcOk r = true) : BgcPost Inv r (bgcApply r) := by
  intro δ _ t hst k hk hkk hend
  have hm := h754 _ hst.inv
  have hA : AgM t.p.ram r := hst.agree
  have hokm : bgcOk t.p.ram = true := by rw [bgcOk_agree hA hm]; exact hok
  have hI : (t.p.regs.p &&& 4 == 0) = false := beq_eq_false_iff_ne.mpr hst.here.i
  obtain ⟨a', x', y', p', c', R, he, hI', hR⟩ :=
    bgc_plain t.p hst.here.code hst.here.pc hst.here.sp hI hokm hm
  have hp' := post_of_call t he rfl hst.here.bad hk hkk
  have hram : (Plan.Mach.run k t).core.p.ram = R := by
    show (Plan.Mach.run k t).p.ram = R; rw [hp']
  refine ⟨⟨?_, hend.2.1, hend.1, ?_, hend.2.2, ?_⟩, ?_, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp']
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp']; exact beq_eq_false_iff_ne.mp hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp']
  · intro i hi
    rw [hram, hR i (mcell_out hi)]
    exact bgcApply_agree hA hm i hi
  · rw [hram]; exact hK _ _ hst.inv hokm hR
  · intro e he'
    have ef : frameS 0xF7 = [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    have hv := hst.frm e he'
    rw [ef] at he'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
    rw [hram]
    rcases he' with rfl | rfl | rfl | rfl <;>
    · rw [hR _ (by decide), bgcApply_keep _ (by decide)]; exact hv

/-- `BgcInv` (the `pBgc` fact) gives `PlayerSize ≤ 1`. -/
theorem bgcInv_754 {x : Ram} (h : BgcInv x) : x 0x754 ≤ 1 := by
  have h1 := h (0x754, .set [0, 1]) (by simp [invCells])
  simp only [VS.mem, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with e | e <;> rw [e] <;> decide

/-- Step (d) with `$754 ≤ 1` from `BgcInv`. -/
theorem bgcPost_ok' {Inv : Ram → Prop} (hB : ∀ x, Inv x → BgcInv x) (hK : BgcKeeps Inv) {r : Ram}
    (hok : bgcOk r = true) : BgcPost Inv r (bgcApply r) :=
  bgcPost_ok (fun x hx => bgcInv_754 (hB x hx)) hK hok

end Smb.Sim.Bgc

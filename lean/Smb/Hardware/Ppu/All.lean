import Smb.Hardware.Ppu.Dma

/-!
# The whole contract: `Spec.All`
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

/-! ## Power-on -/

theorem initOk_holds : Spec.InitOk :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
   by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
   by native_decide, by native_decide, by native_decide, by native_decide⟩

/-! ## Bounds -/

theorem ph_le_flen (y : NES) (h : PpuOk y) : phPos y y.evIdx ≤ y.flen := by
  have hk := h.skip
  rcases h.idx with e | e | e | e | e | e | e <;> simp only [e, phPos]
  rotate_left 6
  · exact UInt32.le_iff_toNat_le.mpr (Nat.le_refl _)
  all_goals rw [h.flen]
  · revert hk; generalize y.skipped = k; bv_decide
  · revert hk; generalize y.skipped = k; bv_decide
  · revert hk; generalize y.skipped = k; bv_decide
  · revert hk; generalize y.skipped = k; bv_decide
  · have hl := h.lineL (Or.inl e)
    simp only [line0]
    revert hk hl; generalize y.skipped = k; generalize y.line = l; bv_decide
  · have hl := h.lineL (Or.inr e)
    simp only [line0]
    revert hk hl; generalize y.skipped = k; generalize y.line = l; bv_decide

theorem bounds_holds : Spec.Bounds := by
  intro s h
  have hn := (min3 (phPos s s.evIdx) s.hitPos s.overflowPos).1
  rw [← h.next] at hn
  have hp := ph_le_flen s h
  have hlt := h.lt
  have hk := h.skip
  have hf := h.flen
  refine ⟨?_, ?_, ?_, h.supp⟩
  · revert hn hp hlt; generalize s.fpos = f; generalize s.nextEv = n; generalize phPos s s.evIdx = q
    generalize s.flen = l; bv_decide
  · rw [hf]; revert hk; generalize s.skipped = k; bv_decide
  · intro hv
    have e := h.vbl hv
    have lo := h.lo
    simp only [e, phLo] at lo
    rw [e] at hn
    simp only [phPos] at hn
    refine ⟨lo, ?_⟩
    revert hn hlt; generalize s.fpos = f; generalize s.nextEv = n; bv_decide

/-! ## The clock-free primitives -/

theorem freeOk_holds : Spec.FreeOk := by
  intro s r c b h
  exact ⟨⟨ok_qv h rfl, rfl⟩, ⟨ok_qv h rfl, rfl⟩, ⟨ok_pk h rfl id Or.inl, rfl⟩,
    ⟨ok_pk h rfl id Or.inl, rfl⟩, ⟨ok_pk h rfl id Or.inl, rfl⟩⟩

/-! ## All -/

theorem all_holds : Spec.All :=
  { init := initOk_holds, bounds := bounds_holds, dot := dotOk_holds, write := writeOk_holds,
    tick := tickOk_holds, read := readOk_holds, readDma := readDmaOk_holds, free := freeOk_holds }

end Smb.Hardware.Ppu

import Smb.Model.Play.Bgc
import Smb.Model.Play.GfxShape

/-!
# `ImpedeShape` for `bgcApply`

On the 13 horizontal cells (`hcOther` and `$755`), `PlayerBGCollision`'s covered paths change nothing or are one
`ImpedePlayerMove` with side `s` (`bgcImpede`): `impedeRam s r` there, i.e. (`Smb.Sim.Bgc.impede_shape`) nothing
if Mario does not move into side `s`, else X − 1 (`s = 1`) or X + 1 (otherwise), `$57 := 0`, `$785 := $10`.
The side is `$45` (moving direction) for a failed landing, `sideOf` of the side check's probe for a wall.
-/
namespace Smb.Model.Play
open Smb.Routine

/-- The horizontal cells. -/
def hcAll : List UInt16 := 0x755 :: hcOther

theorem hc_facts : hcAll.all (fun i => i != 0x1D && i != 0x490 && i != 0xCE && i != 0x9F && i != 0x433 &&
    i != 0x484 && i != 0 && i != 0xEB) = true := by decide

theorem bgcPre_keep (r : Ram) {j : UInt16} (h1 : (j == 0x1D) = false) (h2 : (j == 0x490) = false) :
    bgcPre r j = r j := by
  simp only [bgcPre, h1, h2, Bool.and_false, Bool.cond_false]

theorem footApply_hc (q : Ram) (y : UInt8) {j : UInt16} (h1 : (j == 0x1D) = false) (h2 : (j == 0xCE) = false)
    (h3 : (j == 0x9F) = false) (h4 : (j == 0x433) = false) (h5 : (j == 0x484) = false) (h6 : (j == 0x490) = false) :
    footApply q y j = bif (j == 0x57 || j == 0x785 || j == 0x86 || j == 0x6D) && impeded cart q y then
      impedeRam (q 0x45) q j else q j := by
  simp only [footApply, h1, h2, h3, h4, h5, h6, Bool.false_or, Bool.or_self, Bool.cond_false]

/-- `impedeRam` reads `$57`, `$6D`, `$86`, `$490` and the cell. -/
theorem impedeRam_congr (s : UInt8) {q r : Ram} {j : UInt16} (a : q 0x57 = r 0x57) (b : q 0x6D = r 0x6D)
    (c : q 0x86 = r 0x86) (d : q j = r j) (e : (j == 0x490) = false) : impedeRam s q j = impedeRam s r j := by
  simp only [impedeRam, impedeInto, a, b, c, d, e, Bool.cond_false]

theorem impedeRam_other (s : UInt8) (r : Ram) {j : UInt16} (h0 : (j == 0) = false) (h1 : (j == 0x490) = false)
    (h2 : (j == 0x57 || j == 0x785 || j == 0x86 || j == 0x6D) = false) : impedeRam s r j = r j := by
  simp only [Bool.or_eq_false_iff] at h2
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2
  simp only [impedeRam, h0, h1, a, b, c, d, Bool.cond_false]
  cases impedeInto s r <;> rfl

theorem bgc_shape (r : Ram) {i : UInt16} (h : i ∈ hcAll) :
    bgcApply r i = match bgcImpede r with
      | none => r i
      | some s => impedeRam s r i := by
  have hf := List.all_eq_true.mp hc_facts i h
  simp only [bne, Bool.and_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f0⟩, -⟩ := hf
  have q1 := fun j (a : (j == 0x1D) = false) (b : (j == 0x490) = false) => bgcPre_keep r a b
  have p57 := q1 0x57 rfl rfl
  have p6d := q1 0x6D rfl rfl
  have p86 := q1 0x86 rfl rfl
  have pi := q1 i f1 f2
  have hq : ∀ s, impedeRam s (bgcPre r) i = impedeRam s r i := fun s => impedeRam_congr s p57 p6d p86 pi f2
  have fk := fun (q : Ram) (y : UInt8) (j : UInt16) (a1 : (j == 0x1D) = false) (a2 : (j == 0xCE) = false)
    (a3 : (j == 0x9F) = false) (a4 : (j == 0x433) = false) (a5 : (j == 0x484) = false)
    (a6 : (j == 0x490) = false) => footApply_hc q y a1 a2 a3 a4 a5 a6
  cases hw : bgcW.contains i
  · have hw' : (i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D) = false := by
      revert hw; simp only [bgcW, List.contains_cons, List.contains_nil, Bool.or_false]
      cases i == 0x57 <;> cases i == 0x785 <;> cases i == 0x86 <;> cases i == 0x6D <;> simp
    rw [bgcApply_keep r hw]
    cases bgcImpede r <;> simp only [impedeRam_other _ r f0 f2 hw']
  · have hw' : (i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D) = true := by
      revert hw; simp only [bgcW, List.contains_cons, List.contains_nil, Bool.or_false, f1, f2, f3, f4, f5, f6,
        Bool.false_or]
      cases i == 0x57 <;> cases i == 0x785 <;> cases i == 0x86 <;> cases i == 0x6D <;> simp
    simp only [bgcApply, hw, Bool.cond_true, bgcRaw, bgcImpede]
    have e57 := fk (bgcPre r) (bgcY (bgcPre r)) 0x57 rfl rfl rfl rfl rfl rfl
    have e6d := fk (bgcPre r) (bgcY (bgcPre r)) 0x6D rfl rfl rfl rfl rfl rfl
    have e86 := fk (bgcPre r) (bgcY (bgcPre r)) 0x86 rfl rfl rfl rfl rfl rfl
    have ei := fk (bgcPre r) (bgcY (bgcPre r)) i f1 f3 f4 f5 f6 f2
    simp only [hw', Bool.true_and] at ei
    simp only [show ((0x57 : UInt16) == 0x57 || (0x57 : UInt16) == 0x785 || (0x57 : UInt16) == 0x86 || (0x57 : UInt16) == 0x6D) = true from rfl,
      show ((0x6D : UInt16) == 0x57 || (0x6D : UInt16) == 0x785 || (0x6D : UInt16) == 0x86 || (0x6D : UInt16) == 0x6D) = true from rfl,
      show ((0x86 : UInt16) == 0x57 || (0x86 : UInt16) == 0x785 || (0x86 : UInt16) == 0x86 || (0x86 : UInt16) == 0x6D) = true from rfl,
      Bool.true_and] at e57 e6d e86
    cases hg : bgcGo r <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false]
    · exact pi
    · cases hm : impeded cart (bgcPre r) (bgcY (bgcPre r)) <;> simp only [Bool.cond_true, Bool.cond_false]
      · rw [hm, Bool.cond_false] at e57 e6d e86 ei
        cases sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r))) <;> simp only [Bool.cond_true, Bool.cond_false]
        · rw [ei, pi]
        · rw [impedeRam_congr _ (e57.trans p57) (e6d.trans p6d) (e86.trans p86) (ei.trans pi) f2]
      · rw [hm, Bool.cond_true] at ei
        rw [ei, hq]

end Smb.Model.Play

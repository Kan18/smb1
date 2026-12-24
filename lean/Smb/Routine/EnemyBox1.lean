import Smb.Routine.EnemyBox

/-! # The box of the enemy in slot 1 (see `EnemyBox`) -/
namespace Smb.Routine.EnemyBox
open Smb.Routine
set_option linter.unusedVariables false

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem box1_0 (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48EE callCode) (h2 : CodeAt prg 0x61FD boxData)
    (h3 : CodeAt prg 0x6243 boxCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 1) (hb : ram 0x49B = 0) (s : Seen ram 2) :
    Boxed ram 2 0x3D9 0x4B4 0x4B6 (boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  simp only [CodeAt, callCode, UInt16.reduceAdd] at h1
  simp only [CodeAt, boxData, UInt16.reduceAdd] at h2
  simp only [CodeAt, boxCode, UInt16.reduceAdd] at h3
  generalize hr : boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold boxRun at hr
  sym_run hr [h1, h2, h3, hI, h8, hb]
  all_goals
    intros
    clear h1 h2 h3 hI
    subst_vars
    have e1 : ((UInt8.toUInt16 135) &&& 2047 : UInt16) = 135 := by decide
    have e2 : ((UInt8.toUInt16 110) &&& 2047 : UInt16) = 110 := by decide
    have e3 : ((UInt8.toUInt16 136) &&& 2047 : UInt16) = 136 := by decide
    have e4 : ((UInt8.toUInt16 111) &&& 2047 : UInt16) = 111 := by decide
    simp only [Boxed, Clear, objX, objPage, gxoBits, gxoR, gxoL, offBits, edgePageDiff, at16, UInt8.reduceAdd, e1, e2, e3, e4, Bool.cond_true, Bool.cond_false, bne] at *
    clear e1 e2 e3 e4
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun m => ?_⟩
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem box1_3 (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48EE callCode) (h2 : CodeAt prg 0x61FD boxData)
    (h3 : CodeAt prg 0x6243 boxCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 1) (hb : ram 0x49B = 3) (s : Seen ram 2) :
    Boxed ram 2 0x3D9 0x4B4 0x4B6 (boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  simp only [CodeAt, callCode, UInt16.reduceAdd] at h1
  simp only [CodeAt, boxData, UInt16.reduceAdd] at h2
  simp only [CodeAt, boxCode, UInt16.reduceAdd] at h3
  generalize hr : boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold boxRun at hr
  sym_run hr [h1, h2, h3, hI, h8, hb]
  all_goals
    intros
    clear h1 h2 h3 hI
    subst_vars
    have e1 : ((UInt8.toUInt16 135) &&& 2047 : UInt16) = 135 := by decide
    have e2 : ((UInt8.toUInt16 110) &&& 2047 : UInt16) = 110 := by decide
    have e3 : ((UInt8.toUInt16 136) &&& 2047 : UInt16) = 136 := by decide
    have e4 : ((UInt8.toUInt16 111) &&& 2047 : UInt16) = 111 := by decide
    simp only [Boxed, Clear, objX, objPage, gxoBits, gxoR, gxoL, offBits, edgePageDiff, at16, UInt8.reduceAdd, e1, e2, e3, e4, Bool.cond_true, Bool.cond_false, bne] at *
    clear e1 e2 e3 e4
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun m => ?_⟩
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem box1_9 (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48EE callCode) (h2 : CodeAt prg 0x61FD boxData)
    (h3 : CodeAt prg 0x6243 boxCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 1) (hb : ram 0x49B = 9) (s : Seen ram 2) :
    Boxed ram 2 0x3D9 0x4B4 0x4B6 (boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  simp only [CodeAt, callCode, UInt16.reduceAdd] at h1
  simp only [CodeAt, boxData, UInt16.reduceAdd] at h2
  simp only [CodeAt, boxCode, UInt16.reduceAdd] at h3
  generalize hr : boxRun ⟨⟨0xC8EE, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold boxRun at hr
  sym_run hr [h1, h2, h3, hI, h8, hb]
  all_goals
    intros
    clear h1 h2 h3 hI
    subst_vars
    have e1 : ((UInt8.toUInt16 135) &&& 2047 : UInt16) = 135 := by decide
    have e2 : ((UInt8.toUInt16 110) &&& 2047 : UInt16) = 110 := by decide
    have e3 : ((UInt8.toUInt16 136) &&& 2047 : UInt16) = 136 := by decide
    have e4 : ((UInt8.toUInt16 111) &&& 2047 : UInt16) = 111 := by decide
    simp only [Boxed, Clear, objX, objPage, gxoBits, gxoR, gxoL, offBits, edgePageDiff, at16, UInt8.reduceAdd, e1, e2, e3, e4, Bool.cond_true, Bool.cond_false, bne] at *
    clear e1 e2 e3 e4
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun m => ?_⟩
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

#print axioms box1_0
#print axioms box1_3
#print axioms box1_9
end Smb.Routine.EnemyBox

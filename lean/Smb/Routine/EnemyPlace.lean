import Smb.Data.ProofRom
import Smb.Routine.EnemyBox

/-!
# What a goomba's turn computes before its box

`$C8E5`: `GetEnemyOffscreenBits`, whose low half are the bits for left and right (`BitsAt`). `$C8E8`: `RelativeEnemyPosition`, the place on the screen
(`PlaceAt`). Both for slot 0 or 1, on the plain machine, from the call to the return.
-/
namespace Smb.Routine.EnemyBox
open Smb.Routine Smb.Symbolic Smb.Plain

def bitsCall : List UInt8 := smbPrg% 0xC8E5 3
def enemyBitsCode : List UInt8 := smbPrg% 0xF1AF 7
def addBitsCode : List UInt8 := smbPrg% 0xF1BA 41
def placeCall : List UInt8 := smbPrg% 0xC8E8 3
def enemyPlaceCode : List UInt8 := smbPrg% 0xF152 7
def addPlaceCode : List UInt8 := smbPrg% 0xF165 27

def BitsAt (ram : UInt16 → UInt8) (x : UInt8) (f : Plain) : Prop :=
  f.regs.pc = 0xC8E8 ∧ f.bad = false ∧ f.ram 0x3D1 &&& (0x0F : UInt8) = (gxoBits ram x) >>> (4 : UInt8)
def PlaceAt (ram : UInt16 → UInt8) (x : UInt8) (f : Plain) : Prop :=
  f.regs.pc = 0xC8EB ∧ f.bad = false ∧ f.ram 0x3AE = objX ram x - ram 0x71C

def bitsRun (m : Nat) (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xC8E8 (m + 200)).run s).2
theorem at_stop (stop : UInt16) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool) :
    ∀ n, ((CPU.runTo (σ := Plain) stop n).run ⟨⟨stop, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = ⟨⟨stop, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩
  | 0 => rfl
  | n + 1 => runTo_snd_stop _ stop n rfl
def placeRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xC8EB 40).run s).2
set_option linter.unusedVariables false

set_option maxHeartbeats 40000000 in
theorem place0 (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48E8 placeCall) (h2 : CodeAt prg 0x7152 enemyPlaceCode)
    (h3 : CodeAt prg 0x7165 addPlaceCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 0) :
    PlaceAt ram 1 (placeRun ⟨⟨0xC8E8, a, 0, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, placeCall, UInt16.reduceAdd] at h1
  simp only [CodeAt, enemyPlaceCode, UInt16.reduceAdd] at h2
  simp only [CodeAt, addPlaceCode, UInt16.reduceAdd] at h3
  generalize hr : placeRun ⟨⟨0xC8E8, a, 0, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold placeRun at hr
  sym_run hr [h1, h2, h3, hI, h8]
  all_goals
    intros
    clear h1 h2 h3 hI
    subst_vars
    have e1 : ((UInt8.toUInt16 135) &&& 2047 : UInt16) = 135 := by decide
    simp only [PlaceAt, objX, UInt8.reduceAdd, e1] at *
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
theorem place1 (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48E8 placeCall) (h2 : CodeAt prg 0x7152 enemyPlaceCode)
    (h3 : CodeAt prg 0x7165 addPlaceCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 1) :
    PlaceAt ram 2 (placeRun ⟨⟨0xC8E8, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, placeCall, UInt16.reduceAdd] at h1
  simp only [CodeAt, enemyPlaceCode, UInt16.reduceAdd] at h2
  simp only [CodeAt, addPlaceCode, UInt16.reduceAdd] at h3
  generalize hr : placeRun ⟨⟨0xC8E8, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold placeRun at hr
  sym_run hr [h1, h2, h3, hI, h8]
  all_goals
    intros
    clear h1 h2 h3 hI
    subst_vars
    have e1 : ((UInt8.toUInt16 136) &&& 2047 : UInt16) = 136 := by decide
    simp only [PlaceAt, objX, UInt8.reduceAdd, e1] at *
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem bits0 (m : Nat) (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48E5 bitsCall) (h2 : CodeAt prg 0x71AF enemyBitsCode)
    (h3 : CodeAt prg 0x71BA addBitsCode) (hxtab : CodeAt prg 0x71E3 xOffscreenBitsData) (hxcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hytab : CodeAt prg 0x722B yOffscreenBitsData) (hycode : CodeAt prg 0x7234 getYOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 0) :
    BitsAt ram 1 (bitsRun m ⟨⟨0xC8E5, a, 0, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, bitsCall, UInt16.reduceAdd] at h1
  simp only [CodeAt, enemyBitsCode, UInt16.reduceAdd] at h2
  simp only [CodeAt, addBitsCode, UInt16.reduceAdd] at h3
  have hr1 : prg 0x722A = 0x60 := by
    have h := hxcode; simp only [CodeAt, getXOffscreenBitsCode, UInt16.reduceAdd] at h; simp [h]
  have hr2 : prg 0x726C = 0x60 := by
    have h := hycode; simp only [CodeAt, getYOffscreenBitsCode, UInt16.reduceAdd] at h; simp [h]
  generalize hr : bitsRun m ⟨⟨0xC8E5, a, 0, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold bitsRun at hr
  sym_run hr [h1, h2, h3, hr1, hr2, hI, h8, gxoRam, gyoRam] until 51432
    calls [getXOffscreenBits_call, getYOffscreenBits_call]
  all_goals
    intros
    clear h1 h2 h3 hr1 hr2 hxtab hxcode hytab hycode hdcode hI
    rw [at_stop] at hr
    subst_vars
    simp only [BitsAt, bne] at *
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    simp only [gxoBits, gxoR, gxoL, objX, objPage] at *
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem bits1 (m : Nat) (a y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x48E5 bitsCall) (h2 : CodeAt prg 0x71AF enemyBitsCode)
    (h3 : CodeAt prg 0x71BA addBitsCode) (hxtab : CodeAt prg 0x71E3 xOffscreenBitsData) (hxcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hytab : CodeAt prg 0x722B yOffscreenBitsData) (hycode : CodeAt prg 0x7234 getYOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 8 = 1) :
    BitsAt ram 2 (bitsRun m ⟨⟨0xC8E5, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, bitsCall, UInt16.reduceAdd] at h1
  simp only [CodeAt, enemyBitsCode, UInt16.reduceAdd] at h2
  simp only [CodeAt, addBitsCode, UInt16.reduceAdd] at h3
  have hr1 : prg 0x722A = 0x60 := by
    have h := hxcode; simp only [CodeAt, getXOffscreenBitsCode, UInt16.reduceAdd] at h; simp [h]
  have hr2 : prg 0x726C = 0x60 := by
    have h := hycode; simp only [CodeAt, getYOffscreenBitsCode, UInt16.reduceAdd] at h; simp [h]
  generalize hr : bitsRun m ⟨⟨0xC8E5, a, 1, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
  unfold bitsRun at hr
  sym_run hr [h1, h2, h3, hr1, hr2, hI, h8, gxoRam, gyoRam] until 51432
    calls [getXOffscreenBits_call, getYOffscreenBits_call]
  all_goals
    intros
    clear h1 h2 h3 hr1 hr2 hxtab hxcode hytab hycode hdcode hI
    rw [at_stop] at hr
    subst_vars
    simp only [BitsAt, bne] at *
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    simp only [gxoBits, gxoR, gxoL, objX, objPage] at *
    (try sym_exec [bne])
    fun_congr
    bv_decide (config := { enums := false })

#print axioms place0
#print axioms place1
#print axioms bits0
#print axioms bits1
end Smb.Routine.EnemyBox

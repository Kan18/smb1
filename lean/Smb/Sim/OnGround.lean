import Smb.Data.ProofRom
import Smb.Sim.Move

/-!
# `OnGroundStateSub` (`$B35A`), composed without unfolding its callees

```
OnGroundStateSub:  jsr GetPlayerAnimSpeed     $B35A
                   lda Left_Right_Buttons     $B35D
                   beq +2 / sta PlayerFacingDir
                   jsr ImposeFriction         $B363
                   jsr MovePlayerHorizontally $B366
                   sta Player_X_Scroll        $B369
                   rts                        $B36C
```

`onGround_call`: the ROM call theorem, by `sym_run … calls [animSpeed_call, imposeFriction_call,
movePlayerHorizontally_call]` with the three callees' closed forms **irreducible**: the run only needs
their frame lemmas (`…_frame`: a cell outside the write set is unchanged) to read back the return
addresses and `Left_Right_Buttons`. `S = $F5`, as in every play run (`PlayerCtrlRoutine` at `$F7`, the
`jsr PlayerMovementSubs` and the `JumpEngine` dispatch, which pulls its own return address).

`onGround_agree`: its RAM agrees with the model's `onGroundApply` outside `Junk`, from the callees'
bridges (`anim_eq`, `fric_eq`, `mph_agree`) and `respects` lemmas only.
-/
namespace Smb.Sim

open Smb.Routine Smb.Model.Play

/-- `$B35A`–`$B36C`. -/
def onGroundCode : List UInt8 :=
  smbPrg% 0xB35A 19

theorem animRam_frame (r : UInt16 → UInt8) (i : UInt16)
    (h : (i == 0x70C || i == 0x703 || i == 0x57 || i == 0x705 || i == 0x45) = false) : animRam r i = r i := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [animRam, h1, h2, h3, h4, h5, Bool.false_and, Bool.false_or, Bool.cond_false]

theorem frictionRam_frame (lr : UInt8) (r : UInt16 → UInt8) (i : UInt16)
    (h : (i == 0x705 || i == 0x57 || i == 0x700) = false) : frictionRam lr r i = r i := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [frictionRam, h1, h2, h3, Bool.false_and, Bool.cond_false]

theorem mphRam_frame (sp : UInt8) (r : UInt16 → UInt8) (i : UInt16)
    (h : (i == 0x400 || i == 0x86 || i == 0x6D || i == 0 || i == 1 || i == 2 ||
      i == (0x100 ||| sp.toUInt16) &&& 0x7FF) = false) : mphRam sp r i = r i := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [mphRam, h1, h2, h3, h4, h5, h6, h7, Bool.and_false, Bool.cond_false]

/-- The two return-address bytes a `jsr` from `$B3xx` at `S = $F5` leaves at `$1F5`/`$1F4`. -/
def stk (lo : UInt8) (r : Ram) : Ram := fun i => bif i == 500 then lo else bif i == 501 then 179 else r i

/-- `A` after `MovePlayerHorizontally` from RAM `r`. -/
def ogA (r : Ram) : UInt8 := bif r 0x70E == 0 then mphCarry r + mphHi (r 0x57) else r 0x70E

def ogEnd (r3 : Ram) : Ram := fun i => bif i == 0x6FF then ogA r3 else mphRam 0xF3 r3 i

/-- RAM at the `rts`, no direction held / a direction held (written out: `sym_exec` does not unfold
`stk` in argument position). -/
def ogZ (ram : Ram) : Ram := ogEnd (fun i => bif i == 500 then 104 else bif i == 501 then 179 else
  frictionRam 0 (fun i => bif i == 500 then 101 else bif i == 501 then 179 else
    animRam (fun i => bif i == 500 then 92 else bif i == 501 then 179 else ram i) i) i)
def ogN (ram : Ram) : Ram := ogEnd (fun i => bif i == 500 then 104 else bif i == 501 then 179 else
  frictionRam (ram 0x0C) (fun i => bif i == 500 then 101 else bif i == 501 then 179 else
    bif i == 51 then ram 0x0C else
    animRam (fun i => bif i == 500 then 92 else bif i == 501 then 179 else ram i) i) i)
def ogRam (ram : Ram) (i : UInt16) : UInt8 := bif ram 0x0C == 0 then ogZ ram i else ogN ram i

section
attribute [local irreducible] animRam frictionRam mphRam mphCarry mphHi animCycles frictionCycles frictionAbs

set_option linter.unusedVariables false

set_option maxHeartbeats 40000000 in
theorem onGround_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB35A ≤ a && a ≤ 0xB36B || 0xB58F ≤ a && a ≤ 0xBF4C) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x335A onGroundCode) (hacode : CodeAt prg 0x358C animSpeedCode)
    (hfcode : CodeAt prg 0x35CC imposeFrictionCode)
    (hhcode : CodeAt prg 0x3F09 movePlayerHorizontallyCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB35A, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB36C, a', x', y', 0xF5, p'⟩, ogRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, onGroundCode, UInt16.reduceAdd] at hcode
  have hr1 : prg 0x35CB = 0x60 := by
    have h := hacode; simp only [CodeAt, animSpeedCode, UInt16.reduceAdd] at h; simp [h]
  have hr2 : prg 0x3623 = 0x60 := by
    have h := hfcode; simp only [CodeAt, imposeFrictionCode, UInt16.reduceAdd] at h; simp [h]
  have hr3 : prg 0x3F4C = 0x60 := by
    have h := hhcode; simp only [CodeAt, movePlayerHorizontallyCode, moveObjectHorizontallyCode,
        List.cons_append, List.nil_append, UInt16.reduceAdd] at h; simp [h]
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB35A, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hr1, hr2, hr3, hI, animRam_frame, frictionRam_frame, mphRam_frame] until 45932
    calls [animSpeed_call, imposeFriction_call, movePlayerHorizontally_call]
  all_goals
    intros
    clear hcode hr1 hr2 hr3 hacode hfcode hhcode
    subst hrun
    subst_vars
    call_finish [ogRam, ogZ, ogN, ogEnd, ogA, animRam_frame, frictionRam_frame, mphRam_frame]

end

/-- `OnGroundStateSub` leaves the stack above `$1F5` alone. -/
theorem ogRam_above (ram : Ram) (i : UInt16) (h1 : 0x1F5 < i) (h2 : i < 0x200) : ogRam ram i = ram i := by
  have a1 : (i == 0x70C || i == 0x703 || i == 0x57 || i == 0x705 || i == 0x45) = false := by
    revert h1 h2; bv_decide
  have a2 : (i == 0x705 || i == 0x57 || i == 0x700) = false := by revert h1 h2; bv_decide
  have a3 : (i == 0x400 || i == 0x86 || i == 0x6D || i == 0 || i == 1 || i == 2 ||
      i == (0x100 ||| (0xF3 : UInt8).toUInt16) &&& 0x7FF) = false := by revert h1 h2; bv_decide
  have b : (i == 500) = false ∧ (i == 501) = false ∧ (i == 0x6FF) = false ∧ (i == 51) = false := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨b1, b2, b3, b4⟩ := b
  unfold ogRam ogZ ogN ogEnd
  cases ram 0x0C == 0 <;>
    simp only [Bool.cond_true, Bool.cond_false, b1, b2, b3, b4, mphRam_frame _ _ _ a3,
      frictionRam_frame _ _ _ a2, animRam_frame _ _ a1]

/-! ## The bridge to the model -/

theorem stk_agree (lo : UInt8) (r : Ram) : Agree Junk (stk lo r) r := by
  intro i hi
  have h1 : (i == 500) = false := by simp only [beq_eq_false_iff_ne]; intro h; exact hi (Or.inr (by subst h; decide))
  have h2 : (i == 501) = false := by simp only [beq_eq_false_iff_ne]; intro h; exact hi (Or.inr (by subst h; decide))
  simp only [stk, h1, h2, Bool.cond_false]

theorem agree_bif_set {f : Ram} {g : Ram} (h : Agree Junk f g) (a : UInt16) (v : UInt8) :
    Agree Junk (fun i => bif i == a then v else f i) (g.set a v) := by
  intro i hi
  by_cases e : i = a
  · subst e; simp
  · simp only [Ram.set, e, ite_false, beq_eq_false_iff_ne.mpr e, Bool.cond_false]; exact h i hi

theorem ogA_eq (r : Ram) : ogA r = (mphOf r).a := by
  unfold mphOf movePlayerHorizontally
  simp only [ogA, mphCarry, mphHi, mphLo, bne]
  generalize r 0x70E = js
  generalize r 0x57 = v
  generalize r 0x400 = mf
  generalize r 0x86 = x
  generalize r 0x6D = pg
  split <;> (simp only []; bv_decide)

theorem onGround_agree (ram : Ram) : Agree Junk (ogRam ram) (onGroundApply ram) := by
  have h1 : Agree Junk (animRam (stk 92 ram)) (animApply ram) := by
    rw [anim_eq]; exact animApply_respects _ _ (stk_agree _ _)
  -- the RAM `ImposeFriction` starts from, and the model's
  have h2 : ∀ (R : Ram) (R' : Ram), Agree Junk R R' →
      Agree Junk (ogEnd (stk 104 (frictionRam (ram 0x0C) (stk 101 R))))
        ((mphApply (fricApply (ram 0x0C) R')).set 0x6FF (mphOf (fricApply (ram 0x0C) R')).a) := by
    intro R R' hR
    have hf : Agree Junk (stk 104 (frictionRam (ram 0x0C) (stk 101 R))) (fricApply (ram 0x0C) R') := by
      refine (stk_agree _ _).trans ?_
      rw [fric_eq]; exact fricApply_respects _ _ _ ((stk_agree _ _).trans hR)
    have hm := (mph_agree 0xF3 (by decide) _).trans (mphApply_respects _ _ hf)
    have := agree_bif_set hm 0x6FF ((mphOf (fricApply (ram 0x0C) R')).a)
    intro i hi
    rw [← this i hi]
    simp only [ogEnd, ogA_eq, mphOf_respects hf]
  intro i hi
  unfold onGroundApply
  simp only [ogRam]
  by_cases hz : ram 0x0C = 0
  · simp only [hz, beq_self_eq_true, cond_true, ite_true]
    have := h2 _ _ h1 i hi
    simp only [ogZ, hz] at this ⊢; exact this
  · have hz' : (ram 0x0C == 0) = false := by simp [hz]
    simp only [hz', Bool.cond_false, hz, ite_false]
    exact h2 _ _ (agree_bif_set h1 0x33 (ram 0x0C)) i hi

end Smb.Sim

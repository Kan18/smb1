import Smb.Sim.MsPreSeg
import Smb.Sim.OnGround
import Smb.Routine.JumpSwimSub
import Smb.Routine.FallingSub
import Smb.Model.Play.Air
import Smb.Exec.Play.Step

/-!
# `JumpSwimSub` (`$B376`) and `FallingSub` (`$B36D`) → `rts` → `$B12E` (`S = $F5` → `$F7`), not swimming,
no jumpspring, vertical speed in `-$40 .. $3F`
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

theorem gravityRam0_frame (aIn sp : UInt8) (r : UInt16 → UInt8) (i : UInt16)
    (h : (i == 0x416 || i == 0xCE || i == 0xB5 || i == 0x433 || i == 0x9F || i == 7 ||
      i == (0x100 ||| sp.toUInt16) &&& 0x7FF) = false) : gravityRam aIn 0 sp r i = r i := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e1 : dummyIdx 0 = 0x416 := by decide
  have e2 : yPosIdx 0 = 0xCE := by decide
  have e3 : yHighIdx 0 = 0xB5 := by decide
  have e4 : yForceIdx 0 = 0x433 := by decide
  have e5 : ySpeedIdx 0 = 0x9F := by decide
  simp only [gravityRam, e1, e2, e3, e4, e5, h1, h2, h3, h4, h5, h6, h7, Bool.cond_false]

/-- The RAM at the `rts`, from the RAM `r0` after `VerticalForce` (`$709`) is set: `ImposeFriction` if a direction
is held (after its `jsr` pushed `$B3B2`), `MovePlayerHorizontally` (after its `jsr` pushed `$B3B5`) and `$6FF`,
the `$709` override in engine state `$0B`, `MovePlayerVertically`'s scratch, and `ImposeGravity` (its `pha` at
`$1F5`). -/
def airRam (r0 : Ram) : Ram :=
  let r1 : Ram := fun i => bif r0 0x0C == 0 then r0 i else
    frictionRam (r0 0x0C) (fun i => bif i == 500 then 0xB2 else bif i == 501 then 0xB3 else r0 i) i
  let r2 : Ram := fun i => bif i == 500 then 0xB5 else bif i == 501 then 0xB3 else r1 i
  let r3 : Ram := fun i => bif i == 0x6FF then ogA r2 else mphRam 0xF3 r2 i
  let r4 : Ram := fun i => bif i == 0x709 && r0 0x0E == 0x0B then 0x28 else r3 i
  gravityRam 0 0 0xF5 (mpvRam r4)

def jsRam (ram : Ram) : Ram := airRam (fun i => bif i == 0x709 && airFall ram then ram 0x70A else ram i)
def fallRam (ram : Ram) : Ram := airRam (fun i => bif i == 0x709 then ram 0x70A else ram i)

section
attribute [local irreducible] frictionRam mphRam mphCarry mphHi frictionCycles frictionAbs gravityRam

set_option linter.unusedVariables false

set_option maxHeartbeats 40000000 in
theorem jumpSwim_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xB376 ≤ a && a ≤ 0xC046) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x3376 jumpSwimCode) (hfcode : CodeAt prg 0x35CC imposeFrictionCode)
    (hhcode : CodeAt prg 0x3F09 movePlayerHorizontallyCode)
    (hvcode : CodeAt prg 0x3F4D movePlayerVerticallyCode) (hgcode : CodeAt prg 0x3FD7 imposeGravityCode)
    (hfrts : prg 0x3623 = 0x60) (hhrts : prg 0x3F4C = 0x60) (hgrts : prg 0x4046 = 0x60)
    (hI : (p &&& 4 == 0) = false) (hswim : ram 0x704 = 0) (hjs : ram 0x70E = 0)
    (hspd : ram 0x9F + 0x40 < 0x80) (hlo : ram 0x1F6 = 0x2D) (hhi : ram 0x1F7 = 0xB1) :
    ∃ j a' x' y' p' c' R, ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB376, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12E, a', x', y', 0xF7, p'⟩, R, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false ∧ R = jsRam ram := by
  simp only [CodeAt, jumpSwimCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB376, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hfrts, hhrts, hgrts, hI, hlo, hhi, mpvRam, frictionRam_frame, mphRam_frame, gravityRam0_frame] until 0xB12E
    calls [imposeFriction_call, movePlayerHorizontally_call, movePlayerVertically_call]
  all_goals
    intros
    clear hcode hfrts hhrts
    subst hrun
    subst_vars
    (try simp only [bne] at *)
    call_fuel
    repeat apply Exists.intro
    refine ⟨?_, ?_, ?_⟩
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | bv_decide (config := { enums := false })
    · bv_decide (config := { enums := false })
    · funext i
      sym_exec [bne, jsRam, airRam, airFall, ogA, gravityRam, mpvRam, mphRam, frictionRam, gravityVel, gravityY, ypos24, yvel16,
        sext16, dummyIdx, yForceIdx, ySpeedIdx, yPosIdx, yHighIdx, mphPos, mphLo, mphHi, mphCarry, pos24, sext, pageIdx,
        posIdx, forceIdx, speedIdx, frictionSpeed, frictionForce, frictionAbs, frictionClamped, frictionRaw, frictionDir]
      fun_congr
      bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
theorem falling_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xB36D ≤ a && a ≤ 0xC046) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode0 : CodeAt prg 0x336D fallingSubCode) (hcode : CodeAt prg 0x3376 jumpSwimCode) (hfcode : CodeAt prg 0x35CC imposeFrictionCode)
    (hhcode : CodeAt prg 0x3F09 movePlayerHorizontallyCode)
    (hvcode : CodeAt prg 0x3F4D movePlayerVerticallyCode) (hgcode : CodeAt prg 0x3FD7 imposeGravityCode)
    (hfrts : prg 0x3623 = 0x60) (hhrts : prg 0x3F4C = 0x60) (hgrts : prg 0x4046 = 0x60)
    (hI : (p &&& 4 == 0) = false) (hjs : ram 0x70E = 0)
    (hspd : ram 0x9F + 0x40 < 0x80) (hlo : ram 0x1F6 = 0x2D) (hhi : ram 0x1F7 = 0xB1) :
    ∃ j a' x' y' p' c' R, ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB36D, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12E, a', x', y', 0xF7, p'⟩, R, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false ∧ R = fallRam ram := by
  simp only [CodeAt, fallingSubCode, UInt16.reduceAdd] at hcode0
  simp only [CodeAt, jumpSwimCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB36D, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode0, hcode, hfrts, hhrts, hgrts, hI, hlo, hhi, mpvRam, frictionRam_frame, mphRam_frame, gravityRam0_frame] until 0xB12E
    calls [imposeFriction_call, movePlayerHorizontally_call, movePlayerVertically_call]
  all_goals
    intros
    clear hcode0 hcode hfrts hhrts
    subst hrun
    subst_vars
    (try simp only [bne] at *)
    call_fuel
    repeat apply Exists.intro
    refine ⟨?_, ?_, ?_⟩
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | bv_decide (config := { enums := false })
    · bv_decide (config := { enums := false })
    · funext i
      sym_exec [bne, fallRam, airRam, airFall, ogA, gravityRam, mpvRam, mphRam, frictionRam, gravityVel, gravityY, ypos24, yvel16,
        sext16, dummyIdx, yForceIdx, ySpeedIdx, yPosIdx, yHighIdx, mphPos, mphLo, mphHi, mphCarry, pos24, sext, pageIdx,
        posIdx, forceIdx, speedIdx, frictionSpeed, frictionForce, frictionAbs, frictionClamped, frictionRaw, frictionDir]
      fun_congr
      bv_decide (config := { enums := false })

end

/-! ## Bridge to the model -/

theorem gravityVel_up (d u m : UInt8) (v : UInt16) : gravityVel 0 d u m v = gravityVel 0 d 0 m v := by
  simp [gravityVel]

theorem grav_agree {X r : Ram} (h : Agree Junk X r) :
    Agree Junk (gravityRam 0 0 0xF5 (mpvRam X)) (gravApply r) := by
  intro i hi
  have e : ∀ a, ¬ Junk a → X a = r a := h
  have nj : ∀ a : UInt16, 8 ≤ a → a < 0x180 → ¬ Junk a := by
    intro a h1 h2 hj; simp only [Junk] at hj; revert h1 h2 hj; bv_decide
  have r416 := e 0x416 (by simp [Junk])
  have rCE := e 0xCE (nj _ (by decide) (by decide))
  have rB5 := e 0xB5 (nj _ (by decide) (by decide))
  have r433 := e 0x433 (by simp [Junk])
  have r9F := e 0x9F (nj _ (by decide) (by decide))
  have r709 := e 0x709 (by simp [Junk])
  have b : (i == 0) = false ∧ (i == 2) = false ∧ (i == 7) = false ∧
      (i == (0x100 ||| (0xF5 : UInt8).toUInt16) &&& 0x7FF) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨b0, b2, b7, bs⟩ := b
  have e1 : dummyIdx 0 = 0x416 := by decide
  have e2 : yPosIdx 0 = 0xCE := by decide
  have e3 : yHighIdx 0 = 0xB5 := by decide
  have e4 : yForceIdx 0 = 0x433 := by decide
  have e5 : ySpeedIdx 0 = 0x9F := by decide
  have m0 : mpvRam X 0 = r 0x709 := by simp [mpvRam, r709]
  have m2 : mpvRam X 2 = 4 := by simp [mpvRam]
  have mr : ∀ a, (a == 0) = false → (a == 2) = false → mpvRam X a = X a := by
    intro a h0 h2; simp [mpvRam, h0, h2]
  simp only [gravityRam, e1, e2, e3, e4, e5, ypos24, yvel16, m0, m2, gravityVel_up _ (mpvRam X 1),
    mr 0x416 rfl rfl, mr 0xCE rfl rfl, mr 0xB5 rfl rfl, mr 0x433 rfl rfl, mr 0x9F rfl rfl, r416, rCE, rB5, r433,
    r9F, b7, bs, Bool.cond_false]
  unfold gravApply
  simp only [Ram.set, ypos24, yvel16, e1, e2, e3, e4, e5]
  by_cases c1 : i = 0x9F
  · subst c1; simp
  by_cases c2 : i = 0x433
  · subst c2; simp
  by_cases c3 : i = 0xB5
  · subst c3; simp
  by_cases c4 : i = 0xCE
  · subst c4; simp
  by_cases c5 : i = 0x416
  · subst c5; simp
  simp only [c1, c2, c3, c4, c5, if_false, beq_eq_false_iff_ne.mpr c1, beq_eq_false_iff_ne.mpr c2,
    beq_eq_false_iff_ne.mpr c3, beq_eq_false_iff_ne.mpr c4, beq_eq_false_iff_ne.mpr c5, Bool.cond_false]
  rw [mr i b0 b2]; exact e i hi

theorem airRam_agree {r0 r : Ram} (h : Agree Junk r0 r) : Agree Junk (airRam r0) (airApply r) := by
  have c0C : r0 0x0C = r 0x0C := h 0x0C (by simp [Junk])
  have c0E : r0 0x0E = r 0x0E := h 0x0E (by simp [Junk])
  -- after `ImposeFriction`
  have h1 : Agree Junk (fun i => bif r0 0x0C == 0 then r0 i else frictionRam (r0 0x0C) (stk 0xB2 r0) i)
      (if r 0x0C = 0 then r else fricApply (r 0x0C) r) := by
    rw [c0C]
    by_cases hz : r 0x0C = 0
    · simp only [hz, beq_self_eq_true, cond_true, ite_true]; exact h
    · have hz' : (r 0x0C == 0) = false := by simp [hz]
      simp only [hz', Bool.cond_false, hz, ite_false]
      rw [fric_eq]; exact fricApply_respects _ _ _ ((stk_agree _ _).trans h)
  generalize hr1 : (if r 0x0C = 0 then r else fricApply (r 0x0C) r) = r1 at h1
  have h2 := (stk_agree 0xB5 _).trans h1
  have hm := (mph_agree 0xF3 (by decide) _).trans (mphApply_respects _ _ h2)
  have h3 : Agree Junk (fun i => bif i == 0x6FF then ogA (stk 0xB5 (fun i => bif r0 0x0C == 0 then r0 i else
      frictionRam (r0 0x0C) (stk 0xB2 r0) i)) else mphRam 0xF3 (stk 0xB5 (fun i => bif r0 0x0C == 0 then r0 i else
      frictionRam (r0 0x0C) (stk 0xB2 r0) i)) i) ((mphApply r1).set 0x6FF (mphOf r1).a) := by
    have := agree_bif_set hm 0x6FF ((mphOf r1).a)
    intro i hi
    rw [← this i hi]
    simp only [ogA_eq, mphOf_respects h2]
  unfold airRam airApply
  rw [hr1]
  refine grav_agree ?_
  by_cases hb : r 0x0E = 0x0B
  · have hb' : (r0 0x0E == 0x0B) = true := by simp [c0E, hb]
    simp only [hb', Bool.and_true, hb, ite_true]
    exact agree_bif_set h3 0x709 0x28
  · have hb' : (r0 0x0E == 0x0B) = false := by simp [c0E, hb]
    simp only [hb', Bool.and_false, Bool.cond_false, hb, ite_false]
    exact h3

theorem jsRam_agree (ram : Ram) : Agree Junk (jsRam ram) (jumpSwimApply ram) := by
  refine airRam_agree fun i _ => ?_
  unfold jsPreApply
  by_cases hf : airFall ram = true
  · simp only [hf, Bool.and_true, ite_true, Ram.set]
    by_cases e : i = 0x709
    · subst e; simp
    · simp [e]
  · have hf' : airFall ram = false := by simpa using hf
    simp [hf']

theorem fallRam_agree (ram : Ram) : Agree Junk (fallRam ram) (fallingApply ram) := by
  refine airRam_agree fun i _ => ?_
  simp only [Ram.set]
  by_cases e : i = 0x709
  · subst e; simp
  · simp [e]

/-! ## The segments on `Mach δ` -/

/-- The vertical speeds `ImposeGravity`'s summary is proved for: `-$40 .. $3F`. -/
def spdVS : VS := .set (((List.range 256).filter fun n => (n.toUInt8 + 0x40 < 0x80 : Bool)).map Nat.toUInt8)

theorem spdVS_mem (v : UInt8) (h : v + 0x40 < 0x80) : spdVS.mem v = true := by
  have hall : (List.range 256).all (fun n => !(n.toUInt8 + 0x40 < 0x80 : Bool) || spdVS.mem n.toUInt8) = true := by
    native_decide
  have := List.all_eq_true.mp hall v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at this
  simpa [h] using this

theorem rom_air : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3376 jumpSwimCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x35CC imposeFrictionCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3F09 movePlayerHorizontallyCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3F4D movePlayerVerticallyCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3FD7 imposeGravityCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3623 [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3F4C [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x4046 [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x336D fallingSubCode = true := by native_decide

theorem codeAt_mph (hc : Code Slice.rom (u : Plain)) : CodeAt u.prg 0x3F09 movePlayerHorizontallyCode := by
  have h := codeAt_of_matches _ _ _ rom_air.2.2.1
  simp only [CodeAt, movePlayerHorizontallyCode, moveObjectHorizontallyCode, List.cons_append,
    List.nil_append, UInt16.reduceAdd] at h ⊢
  simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
  exact h

/-- The cells the air segments write besides the scratch and the stack. -/
def airW : List UInt16 := [0x709, 0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF, 0x416, 0xCE, 0xB5, 0x433, 0x9F]

/-- The callers' frame above `S = $F7` survives (concrete cells). -/
theorem airRam_frm (r0 : Ram) (a : UInt16) (ha : (a == 0x1F8 || a == 0x1F9 || a == 0x1FA || a == 0x1FB) = true) :
    airRam r0 a = r0 a := by
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with ((rfl | rfl) | rfl) | rfl <;>
  · unfold airRam
    rw [gravityRam0_frame _ _ _ _ (by decide)]
    simp only [mpvRam]
    sym_exec [mphRam_frame, frictionRam_frame]

def textJS : String := "entry B376 F5\nexit B12E\ntrack 1e0 1ff\ntrack 0 f\ncell 1f6 2d\ncell 1f7 b1\ntrack 70e\ncell 70e 0\ntrack 9f\ncell 9f 0-3f c0-ff\ntrack 704\ncell 704 0\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cJS : Config.C := Config.parse textJS
def tabJS : Table := cJS.tableWith G0 Smb.prg
def entryJS : Box := { pc := 0xB376, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1F6, .set [0x2D]), (0x1F7, .set [0xB1]), (0x70E, .set [0]), (0x9F, spdVS), (0x704, .set [0])] }

def checkJS : Bool :=
  checkM Slice.rom cJS.exitFn cJS.protFn G0 tabJS && cJS.exit == [0xB12E] && cJS.prot.isEmpty &&
  entryIn G0 tabJS entryJS && allBoxes tabJS segBoxOk

theorem checkJS_ok : checkJS = true := by native_decide

set_option maxRecDepth 100000 in
theorem js_seg :
    SegOk (fun c => At 0xB376 0xF5 c ∧ (preJS c.p.ram ∧ FrameOk 0xF5 c.p.ram)) (fun a => !(tabJS.at a).isEmpty)
      0xB12E (fun c c' => At 0xB12E 0xF7 c' ∧ Agree Junk c'.p.ram (jumpSwimApply c.p.ram) ∧ FrameOk 0xF7 c'.p.ram) := by
  have hk := checkJS_ok
  simp only [checkJS, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hp, hf⟩
    have f6 := hf (0x1F6, 0x2D) (by decide)
    have f7 := hf (0x1F7, 0xB1) (by decide)
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryJS, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · simp [VS.mem, f6]
      · simp [VS.mem, f7]
      · simp [VS.mem, hp.1]
      · exact spdVS_mem _ hp.2.1
      · simp [VS.mem, hp.2.2]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hp, hfr0⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_air
  have f6 := hfr0 (0x1F6, 0x2D) (by decide)
  have f7 := hfr0 (0x1F7, 0xB1) (by decide)
  simp only [Mach.core] at f6 f7
  obtain ⟨j, a', x', y', p', c', R, he, hI', hR⟩ := jumpSwim_call 0xB12E (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_mph hc)
    (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
    (codeAt_rom hc hr.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
    (codeAt_rom hc hr.2.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1 hI hp.2.2 hp.1 hp.2.1 f6 f7
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB12E (j + 0) _ rfl] at he
  have hp' := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp']
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp']; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp']
  · show Agree Junk (Plan.Mach.run k t).p.ram (jumpSwimApply t.p.ram); rw [hp', hR]; exact jsRam_agree _
  · intro e he'
    have hv := hfr0 e ((show ∀ e ∈ frameS 0xF7, e ∈ frameS 0xF5 by decide) e he')
    have ef : frameS 0xF7 = [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    rw [ef] at he'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl <;>
    · show (Plan.Mach.run k t).p.ram _ = _
      rw [hp', hR]
      unfold jsRam
      dsimp only
      rw [airRam_frm _ _ (by decide)]
      simpa [Mach.core] using hv

theorem dom_JS : (List.range 65536).all (fun n => !(!(tabJS.at n.toUInt16).isEmpty) || dV [0xB376, 0xB12E] n.toUInt16) = true := by
  native_decide

def textFA : String := "entry B36D F5\nexit B12E\ntrack 1e0 1ff\ntrack 0 f\ncell 1f6 2d\ncell 1f7 b1\ntrack 70e\ncell 70e 0\ntrack 9f\ncell 9f 0-3f c0-ff\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cFA : Config.C := Config.parse textFA
def tabFA : Table := cFA.tableWith G0 Smb.prg
def entryFA : Box := { pc := 0xB36D, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1F6, .set [0x2D]), (0x1F7, .set [0xB1]), (0x70E, .set [0]), (0x9F, spdVS)] }

def checkFA : Bool :=
  checkM Slice.rom cFA.exitFn cFA.protFn G0 tabFA && cFA.exit == [0xB12E] && cFA.prot.isEmpty &&
  entryIn G0 tabFA entryFA && allBoxes tabFA segBoxOk

theorem checkFA_ok : checkFA = true := by native_decide

set_option maxRecDepth 100000 in
theorem fa_seg :
    SegOk (fun c => At 0xB36D 0xF5 c ∧ (preFA c.p.ram ∧ FrameOk 0xF5 c.p.ram)) (fun a => !(tabFA.at a).isEmpty)
      0xB12E (fun c c' => At 0xB12E 0xF7 c' ∧ Agree Junk c'.p.ram (fallingApply c.p.ram) ∧ FrameOk 0xF7 c'.p.ram) := by
  have hk := checkFA_ok
  simp only [checkFA, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hp, hf⟩
    have f6 := hf (0x1F6, 0x2D) (by decide)
    have f7 := hf (0x1F7, 0xB1) (by decide)
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryFA, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simp [VS.mem, f6]
      · simp [VS.mem, f7]
      · simp [VS.mem, hp.1]
      · exact spdVS_mem _ hp.2
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hp, hfr0⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_air
  have f6 := hfr0 (0x1F6, 0x2D) (by decide)
  have f7 := hfr0 (0x1F7, 0xB1) (by decide)
  simp only [Mach.core] at f6 f7
  obtain ⟨j, a', x', y', p', c', R, he, hI', hR⟩ := falling_call 0xB12E (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.2.2.2.2.2.2.2.2 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_mph hc)
    (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
    (codeAt_rom hc hr.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
    (codeAt_rom hc hr.2.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1 hI hp.1 hp.2 f6 f7
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB12E (j + 0) _ rfl] at he
  have hp' := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp']
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp']; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp']
  · show Agree Junk (Plan.Mach.run k t).p.ram (fallingApply t.p.ram); rw [hp', hR]; exact fallRam_agree _
  · intro e he'
    have hv := hfr0 e ((show ∀ e ∈ frameS 0xF7, e ∈ frameS 0xF5 by decide) e he')
    have ef : frameS 0xF7 = [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    rw [ef] at he'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl <;>
    · show (Plan.Mach.run k t).p.ram _ = _
      rw [hp', hR]
      unfold fallRam
      dsimp only
      rw [airRam_frm _ _ (by decide)]
      simpa [Mach.core] using hv

theorem dom_FA : (List.range 65536).all (fun n => !(!(tabFA.at n.toUInt16).isEmpty) || dV [0xB36D, 0xB12E] n.toUInt16) = true := by
  native_decide

/-! ## Model facts -/

theorem gravApply_respM : RespM gravApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have e1 : dummyIdx 0 = 0x416 := by decide
  have e2 : yPosIdx 0 = 0xCE := by decide
  have e3 : yHighIdx 0 = 0xB5 := by decide
  have e4 : yForceIdx 0 = 0x433 := by decide
  have e5 : ySpeedIdx 0 = 0x9F := by decide
  unfold gravApply
  simp only [Ram.set, ypos24, yvel16, e1, e2, e3, e4, e5, e 0x416 mc, e 0xCE mc, e 0xB5 mc, e 0x433 mc, e 0x9F mc,
    e 0x709 mc, e i hi]

theorem airApply_respM : RespM airApply := by
  intro r r' h
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have h1 : AgreeM (if r 0x0C = 0 then r else fricApply (r 0x0C) r)
      (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r') := by
    rw [e 0x0C mc]; split
    · exact h
    · exact fricApply_respM _ _ _ h
  have h2 := set_respM mphApply_respM 0x6FF ((mphOf (if r 0x0C = 0 then r else fricApply (r 0x0C) r)).a) _ _ h1
  have h3 : AgreeM
      (if r 0x0E = 0x0B then ((mphApply (if r 0x0C = 0 then r else fricApply (r 0x0C) r)).set 0x6FF
        (mphOf (if r 0x0C = 0 then r else fricApply (r 0x0C) r)).a).set 0x709 0x28
       else (mphApply (if r 0x0C = 0 then r else fricApply (r 0x0C) r)).set 0x6FF
        (mphOf (if r 0x0C = 0 then r else fricApply (r 0x0C) r)).a)
      (if r' 0x0E = 0x0B then ((mphApply (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r')).set 0x6FF
        (mphOf (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r')).a).set 0x709 0x28
       else (mphApply (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r')).set 0x6FF
        (mphOf (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r')).a) := by
    rw [← mphOf_respM h1, e 0x0E mc]
    split
    · exact setc_respM 0x709 0x28 _ _ h2
    · exact h2
  exact gravApply_respM _ _ h3

theorem jsPre_respM : RespM jsPreApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have hf : airFall r = airFall r' := by
    simp only [airFall, e 0x9F mc, e 0x0A mc, e 0x0D mc, e 0x708 mc, e 0xCE mc, e 0x706 mc]
  unfold jsPreApply
  rw [hf]
  split
  · simp only [Ram.set, e 0x70A mc, e i hi]
  · exact e i hi

theorem jumpSwim_respM : RespM jumpSwimApply := fun r r' h => airApply_respM _ _ (jsPre_respM _ _ h)
theorem falling_respM : RespM fallingApply := fun r r' h =>
  airApply_respM _ _ (setc_respM 0x709 (r 0x70A) _ _ h |>.trans (by
    intro i hi; simp only [Ram.set, (h 0x70A mc : r 0x70A = r' 0x70A)]))

/-- **`Segs.jumpSwim`** for Mario not swimming, no jumpspring, vertical speed in `-$40 .. $3F`. -/
theorem done_jumpSwim {Inv : Ram → Prop} (hK : FnKeeps Inv jumpSwimApply) :
    ∀ r, preJS r → StSeg Inv r 0xB376 0xF5 (jumpSwimApply r) 0xB12E 0xF7 :=
  fun r hn => fn_stage_frm (C := fun x => preJS x ∧ FrameOk 0xF5 x) js_seg (dom_of_all dom_JS) jumpSwim_respM hK
    (fun x ha hf => ⟨by simp only [preJS, ha 0x70E mc, ha 0x9F mc, ha 0x704 mc]; exact hn, hf⟩)

/-- **`Segs.falling`** with no jumpspring, vertical speed in `-$40 .. $3F`. -/
theorem done_falling {Inv : Ram → Prop} (hK : FnKeeps Inv fallingApply) :
    ∀ r, preFA r → StSeg Inv r 0xB36D 0xF5 (fallingApply r) 0xB12E 0xF7 :=
  fun r hn => fn_stage_frm (C := fun x => preFA x ∧ FrameOk 0xF5 x) fa_seg (dom_of_all dom_FA) falling_respM hK
    (fun x ha hf => ⟨by simp only [preFA, ha 0x70E mc, ha 0x9F mc]; exact hn, hf⟩)

theorem gravApply_keep (r : Ram) (i : UInt16) (h : ¬ (i = 0x416 ∨ i = 0xCE ∨ i = 0xB5 ∨ i = 0x433 ∨ i = 0x9F)) :
    gravApply r i = r i := by
  simp only [not_or] at h
  unfold gravApply; simp only [Ram.set, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ite_false]

theorem fricApply_keep (lr : UInt8) (r : Ram) (i : UInt16) (h : ¬ (i = 0x705 ∨ i = 0x57 ∨ i = 0x700)) :
    fricApply lr r i = r i := by
  simp only [not_or] at h
  unfold fricApply; simp only [Ram.set, h.1, h.2.1, h.2.2, ite_false]

theorem airApply_keep (r : Ram) (i : UInt16) (h : airW.contains i = false) : airApply r i = r i := by
  simp only [airW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := h
  unfold airApply
  rw [gravApply_keep _ _ (by simp only [not_or]; exact ⟨n9, n10, n11, n12, n13⟩)]
  have k1 : ∀ x : Ram, (mphApply x).set 0x6FF (mphOf x).a i = x i := fun x => by
    rw [Ram.set_ne _ _ n8, mphApply_frame _ _ n5 n6 n7]
  split
  · rw [Ram.set_ne _ _ n1, k1]; split
    · rfl
    · exact fricApply_keep _ _ _ (by simp only [not_or]; exact ⟨n2, n3, n4⟩)
  · rw [k1]; split
    · rfl
    · exact fricApply_keep _ _ _ (by simp only [not_or]; exact ⟨n2, n3, n4⟩)

theorem jumpSwim_keep (r : Ram) (i : UInt16) (h : airW.contains i = false) : jumpSwimApply r i = r i := by
  unfold jumpSwimApply
  rw [airApply_keep _ _ h]
  have n : i ≠ 0x709 := by intro e; subst e; simp [airW] at h
  unfold jsPreApply; split
  · exact Ram.set_ne _ _ n
  · rfl

theorem falling_keep (r : Ram) (i : UInt16) (h : airW.contains i = false) : fallingApply r i = r i := by
  unfold fallingApply
  rw [airApply_keep _ _ h]
  have n : i ≠ 0x709 := by intro e; subst e; simp [airW] at h
  exact Ram.set_ne _ _ n

theorem invS_cells_air : (invSpecs.all fun L => L.cells.all fun c => !airW.contains c) = true := by native_decide

theorem keeps_jumpSwim : FnKeeps InvS jumpSwimApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => jumpSwim_keep x c ?_⟩
  simpa using List.all_eq_true.mp (List.all_eq_true.mp invS_cells_air L hL) c hc

theorem keeps_falling : FnKeeps InvS fallingApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => falling_keep x c ?_⟩
  simpa using List.all_eq_true.mp (List.all_eq_true.mp invS_cells_air L hL) c hc

theorem keepsP_jumpSwim : FnKeeps InvQ jumpSwimApply := fnKeeps_P' keeps_jumpSwim fun x => jumpSwim_keep x _ (by decide)
theorem keepsP_falling : FnKeeps InvQ fallingApply := fnKeeps_P' keeps_falling fun x => falling_keep x _ (by decide)

end Smb.Sim

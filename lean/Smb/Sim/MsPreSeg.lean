import Smb.Data.ProofRom
import Smb.Sim.RelSeg
import Smb.Routine.PhysicsCall
import Smb.Exec.Play.Step

/-!
# `PlayerMovementSubs` up to the state dispatch: `$B12B` → `$B33E` (`S = $F7` → `$F5`), not climbing

The `jsr` at `$B12B`, the crouch flag (`crouchApply`), and `PlayerPhysicsSub` (`$B450`, `physics_call`, which
needs `Player_State` ≠ 3) returning to `$B33E`. The model is `physicsApply ∘ crouchApply`. Climbing
(`$1D = 3`) stays the hypothesis `Segs.msPreClimb`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def jsrMs : List UInt8 := smbPrg% 0xB12B 3
def crouchCode : List UInt8 := smbPrg% 0xB329 21

/-- The RAM before `PlayerPhysicsSub`: the crouch flag and the two return addresses. -/
def msStk (ram : Ram) : Ram := fun i =>
  bif i == 0x1F4 then 0x3D else bif i == 0x1F5 then 0xB3 else bif i == 0x1F6 then 0x2D else
  bif i == 0x1F7 then 0xB1 else crouchApply ram i

theorem physicsRam_frame (r : UInt16 → UInt8) (i : UInt16)
    (h : (i == 0 || i == 0x450 || i == 0x456 || i == 0x702 || i == 0x701 || i == 0x783 || i == 0x416 || i == 0x433 ||
      i == 0x709 || i == 0x70A || i == 0x9F || i == 0x1D || i == 0x782 || i == 0x707 || i == 0x708 || i == 0x706 ||
      i == 0xFF) = false) : physicsRam r i = r i := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩ := h
  have hj := (jumpRam_spec r).2 i (Or.inr ⟨h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩)
  simp only [physicsRam, xphysRam, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
    Bool.false_and, Bool.cond_false]
  exact hj

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem msPre_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0xB12B || (0xB329 ≤ a && a ≤ 0xB33D) || (0xB450 ≤ a && a ≤ 0xB58B)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x312B jsrMs) (hc : CodeAt prg 0x3329 crouchCode) (hrts : prg 0x358B = 0x60)
    (hcode : CodeAt prg 0x3424 physicsCode) (hjcode : CodeAt prg 0x3424 jumpStartCode)
    (hI : (p &&& 4 == 0) = false) (hst : ram 0x1D ≠ 3) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB12B, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB33E, a', x', y', 0xF5, p'⟩, physicsRam (msStk ram), prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrMs, crouchCode, UInt16.reduceAdd] at hj hc
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB12B, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hc, hrts, hI, hst, physicsRam_frame] until 0xB33E calls [physics_call]
  all_goals
    intros
    clear hj hc
    subst hrun
    subst_vars
    (try simp only [bne] at *)
    call_fuel
    repeat apply Exists.intro
    apply And.intro
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | (congr 1; funext i; (try sym_exec [bne, msStk, crouchApply]); fun_congr; bv_decide (config := { enums := false }))
    · bv_decide (config := { enums := false })

/-- `fn_stage` for a segment that calls deeper (`S` decreases): the frame at the end is given by the segment's post
(the return addresses it pushed, the caller's frame kept), not by `Above`. -/
theorem fn_stage_frm {Inv : Ram → Prop} {a b : UInt16} {s s' : UInt8} {C : Ram → Prop} {f : Ram → Ram}
    {D : UInt16 → Bool} {r : Ram}
    (h : SegOk (fun c => At a s c ∧ C c.p.ram) D b
      (fun c c' => At b s' c' ∧ Agree Junk c'.p.ram (f c.p.ram) ∧ FrameOk s' c'.p.ram))
    (hD : ∀ x, D x = true → dV [a, b] x = true) (hf : RespM f) (hK : FnKeeps Inv f)
    (hC : ∀ x, AgreeM x r → FrameOk s x → C x) : StSeg Inv r a s (f r) b s' := by
  unfold StSeg Run
  refine seg_mono (P := Stage Inv r a s) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := h δ t ⟨hp.here, hC _ hp.agree hp.frm⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hag, hfr⟩ := hq e
  exact ⟨hat, (agreeM_of_agree hag).trans (hf _ _ hp.agree), hK _ _ hp.inv hag, hfr⟩

/-! ## Bridge to the model -/

theorem msStk_agree (ram : Ram) : Agree Junk (msStk ram) (crouchApply ram) := by
  intro i hi
  have a1 : (i == 0x1F4) = false ∧ (i == 0x1F5) = false ∧ (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4⟩ := a1
  simp only [msStk, e1, e2, e3, e4, Bool.cond_false]

theorem msPre_agree (ram : Ram) : Agree Junk (physicsRam (msStk ram)) (msPreApply ram) := by
  have h1 := physics_agree (msStk ram)
  have h2 : Agree Junk (physicsApply (msStk ram)) (physicsApply (crouchApply ram)) :=
    (Respects.comp jumpApply_respects xPhysApply_respects) _ _ (msStk_agree ram)
  exact h1.trans h2

/-! ## The segment on `Mach δ` -/

def textMS : String := "entry B12B F7\nexit B33E\ntrack 1e0 1ff\ntrack 0 f\ntrack 1d\ncell 1d 0-2 4-ff\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cMS : Config.C := Config.parse textMS
def tabMS : Table := cMS.tableWith G0 Smb.prg
def notClimb : VS := .set (((List.range 256).filter fun n => n != 3).map Nat.toUInt8)
def entryMS : Box := { pc := 0xB12B, s := 0xF7, a := .top, x := .top, y := .top, p := pI, cells := [(0x1D, notClimb)] }

def checkMS : Bool :=
  checkM Slice.rom cMS.exitFn cMS.protFn G0 tabMS && cMS.exit == [0xB33E] && cMS.prot.isEmpty &&
  entryIn G0 tabMS entryMS && allBoxes tabMS segBoxOk

theorem checkMS_ok : checkMS = true := by native_decide

theorem rom_ms : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x312B jsrMs = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3329 crouchCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x358B [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3424 physicsCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3424 jumpStartCode = true := by native_decide

def notClimb_all : (List.range 256).all (fun n => !(n.toUInt8 != 3) || notClimb.mem n.toUInt8) = true := by
  native_decide

theorem notClimb_mem (v : UInt8) (h : v ≠ 3) : notClimb.mem v = true := by
  have := List.all_eq_true.mp notClimb_all v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at this
  simpa [h] using this

set_option maxRecDepth 100000 in
theorem msPre_seg :
    SegOk (fun c => At 0xB12B 0xF7 c ∧ (c.p.ram 0x1D ≠ 3 ∧ FrameOk 0xF7 c.p.ram)) (fun a => !(tabMS.at a).isEmpty)
      0xB33E (fun c c' => At 0xB33E 0xF5 c' ∧ Agree Junk c'.p.ram (msPreApply c.p.ram) ∧ FrameOk 0xF5 c'.p.ram) := by
  have hk := checkMS_ok
  simp only [checkMS, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hn, -⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryMS, List.mem_cons, List.mem_nil_iff, or_false] at hd
      subst hd; exact notClimb_mem _ hn
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hn, hfr0⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_ms
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := msPre_call 0xB33E (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl)).1 (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.2.2 (Nat.le_of_ble_eq_true rfl)) hI hn
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB33E (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (msPreApply t.p.ram); rw [hp]; exact msPre_agree _
  · intro e he
    show (Plan.Mach.run k t).p.ram e.1 = e.2; rw [hp]
    show physicsRam (msStk t.p.ram) e.1 = e.2
    have f8 := hfr0 (0x1F8, 0xF5) (by decide)
    have f9 := hfr0 (0x1F9, 0xAE) (by decide)
    have fa := hfr0 (0x1FA, 0x77) (by decide)
    have fb := hfr0 (0x1FB, 0x81) (by decide)
    simp only [Mach.core] at f8 f9 fa fb
    simp only [frameS, ite_true, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [physicsRam_frame _ _ (by decide)]; simp [msStk, crouchApply, f8, f9, fa, fb])

theorem dom_MS : (List.range 65536).all (fun n => !(!(tabMS.at n.toUInt16).isEmpty) || dV [0xB12B, 0xB33E] n.toUInt16) = true := by
  native_decide

/-! ## Model facts -/

theorem jumpApply_respM : RespM jumpApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have hin : jumpInOf r = jumpInOf r' := by
    simp only [jumpInOf, e 0x70E mc, e 0x0A mc, e 0x0D mc, e 0x1D mc, e 0x704 mc, e 0x782 mc, e 0x9F mc, e 0xB5 mc,
      e 0xCE mc, e 0x700 mc, e 0x47D mc, e 0x754 mc]
  unfold jumpApply
  rw [hin]
  split
  · simp only [Ram.set, e 0xB5 mc, e 0xCE mc, e i hi]
  · exact e i hi

theorem xPhysApply_respM : RespM xPhysApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have hin : xPhysInOf r = xPhysInOf r' := by
    simp only [xPhysInOf, e 0x1D mc, e 0x700 mc, e 0x74E mc, e 0x0C mc, e 0x45 mc, e 0x0A mc, e 0x783 mc, e 0x703 mc,
      e 0x0E mc, e 0x33 mc]
  unfold xPhysApply
  rw [hin]
  simp only [Ram.set, e i hi]

theorem crouch_respM : RespM crouchApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [crouchApply, e 0x754 mc, e 0x1D mc, e 0x714 mc, e 0x0B mc, e i hi]

theorem msPre_respM : RespM msPreApply :=
  fun r r' h => xPhysApply_respM _ _ (jumpApply_respM _ _ (crouch_respM _ _ h))

/-- **`Segs.msPre` when not climbing.** -/
theorem done_msPre {Inv : Ram → Prop} (hK : FnKeeps Inv msPreApply) :
    ∀ r, r 0x1D ≠ 3 → StSeg Inv r 0xB12B 0xF7 (msPreApply r) 0xB33E 0xF5 :=
  fun r hn => fn_stage_frm (C := fun x => x 0x1D ≠ 3 ∧ FrameOk 0xF7 x) msPre_seg (dom_of_all dom_MS) msPre_respM hK
    (fun x ha hf => ⟨by rw [ha 0x1D mc]; exact hn, hf⟩)

/-- The cells `msPreApply` may write. -/
def msW : List UInt16 := [0x714, 0x450, 0x456, 0x702, 0x701, 0x783, 0x782, 0x416, 0x433, 0x707, 0x708, 0x1D, 0x706,
  0x709, 0x70A, 0x9F, 0xFF]

theorem msPreApply_keep (r : Ram) (i : UInt16) (h : msW.contains i = false) : msPreApply r i = r i := by
  simp only [msW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := h
  unfold msPreApply physicsApply
  rw [xPhysApply_frame _ _ (by simp only [not_or]; exact ⟨n2, n3, n4, n5, n6⟩),
    jumpApply_frame _ _ (by simp only [not_or]; exact ⟨n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩)]
  simp only [crouchApply, beq_eq_false_iff_ne.mpr n1, Bool.cond_false]

theorem invS_cells_ms : (invSpecs.all fun L => L.cells.all fun c => !msW.contains c) = true := by native_decide

theorem keeps_msPre : FnKeeps InvS msPreApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => msPreApply_keep x c ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_ms L hL) c hc
  simpa using this

theorem keepsP_msPre : FnKeeps InvQ msPreApply := fnKeeps_P' keeps_msPre fun x => msPreApply_keep x _ (by decide)

end Smb.Sim

import Smb.Sim.TimersCall

/-!
# The handler's timers (`$80F0`→`$8138`, `S = $FC`) as a staged segment

`timers_seg` (`Mach δ`: safety from a box table, the post-state from `timers_call`), `done_timers` (the
`Hyps.timers` field), `keeps_timers`/`keepsP_timers` (`InvS`/`InvQ`; `StarInvincibleTimer` `$79F` is the one cell of
`InvS` the timers write, and it stays 0).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def textTM : String := "entry 80F0 FC\nexit 8138\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cTM : Config.C := Config.parse textTM
def tabTM : Table := cTM.tableWith G0 Smb.prg

def checkTM : Bool :=
  checkM Slice.rom cTM.exitFn cTM.protFn G0 tabTM && cTM.exit == [0x8138] && cTM.prot.isEmpty &&
  entryIn G0 tabTM (topBox 0x80F0 0xFC) && allBoxes tabTM segBoxOk

theorem checkTM_ok : checkTM = true := by native_decide

theorem rom_tm : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x00F0 timersCode = true := by native_decide

/-- The cells the timers write: `$00`, `$09`, `$747`, `$77F`, `$780`-`$7A3`, `$7A7`-`$7AD`. -/
def tmW (i : UInt16) : Bool :=
  i == 0 || i == 9 || i == 0x747 || i == 0x77F || (0x780 ≤ i && i ≤ 0x7A3) || (0x7A7 ≤ i && i ≤ 0x7AD)

theorem timersApply_out (r : Ram) (i : UInt16) (h : tmW i = false) : timersApply r i = r i := by
  simp only [tmW, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨h0, h9⟩, h47⟩, h7F⟩, hT⟩, hR⟩ := h
  have a1 : (i == 0x7A7) = false ∧ (i == 0x7A8) = false ∧ (i == 0x7A9) = false ∧ (i == 0x7AA) = false ∧
      (i == 0x7AB) = false ∧ (i == 0x7AC) = false ∧ (i == 0x7AD) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hR; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := a1
  have hT' : ∀ x : UInt8, x ≤ 0x23 → (0x780 ≤ i && i ≤ 0x780 + x.toUInt16) = false := by
    intro x hx; revert hT hx; bv_decide
  have ht : tTop r ≤ 0x23 := by simp only [tTop]; cases (r 0x77F - 1) &&& 0x80 != 0 <;> decide
  simp only [timersApply, rotApply, inc09, tDecN, tCtrl, e1, e2, e3, e4, e5, e6, e7, h0, h9, h47, h7F,
    hT' _ ht, Bool.false_and, Bool.cond_false]
  cases r 0x776 &&& 1 != 0 <;> cases r 0x747 != 0 && r 0x747 - 1 != 0 <;> rfl

theorem timers_seg :
    SegOk (fun c => At 0x80F0 0xFC c ∧ True) (fun a => !(tabTM.at a).isEmpty) 0x8138
      (fun c c' => At 0x8138 0xFC c' ∧ Agree Junk c'.p.ram (timersApply c.p.ram) ∧ Above 0xFC c.p.ram c'.p.ram) := by
  have hk := checkTM_ok
  simp only [checkTM, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := timers_call 0x8138 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rom_tm (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0x8138 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (timersApply t.p.ram); rw [hp]; intro _ _; rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    exact timersApply_out _ i (by simp only [tmW]; revert h1 h2; bv_decide)

theorem dom_TM : (List.range 65536).all (fun n => !(!(tabTM.at n.toUInt16).isEmpty) || dV [0x80F0, 0x8138] n.toUInt16) = true := by
  native_decide

theorem timers_respM : RespM timersApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have n : ∀ a : UInt16, Mcell a = false → (i == a) = false := fun a ha => by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc (a := i) ha hi |>.symm
  simp only [timersApply, rotApply, inc09, tDecN, tCtrl, tTop, n 0x7A7 (by decide), n 0x7A8 (by decide),
    n 0x7A9 (by decide), n 0x7AA (by decide), n 0x7AB (by decide), n 0x7AC (by decide), n 0x7AD (by decide),
    n 0 (by decide), Bool.cond_false, e 0x776 (by decide), e 0x747 (by decide), e 0x77F (by decide),
    e 0x09 (by decide), e i hi]
  rfl

theorem done_timers {Inv : Ram → Prop} (hK : FnKeeps Inv timersApply) :
    ∀ r, StSeg Inv r 0x80F0 0xFC (timersApply r) 0x8138 0xFC :=
  fun _ => fn_stage (C := fun _ => True) timers_seg (dom_of_all dom_TM) timers_respM hK (fun _ _ _ => trivial)

/-- `fnKeeps_invS`, where `f` may use `InvS` of its argument. -/
theorem fnKeeps_invS' {f : Ram → Ram}
    (hc : ∀ L ∈ invSpecs, ∀ c ∈ L.cells, junkB c = false ∧ ∀ x, InvS x → f x c = x c) : FnKeeps InvS f := by
  intro x y hx hag j hj
  refine invSpecs[j].P_congr (fun c hc' => ?_) (hx j hj)
  obtain ⟨h1, h2⟩ := hc _ (List.getElem_mem hj) c hc'
  rw [hag c (not_junk h1), h2 x hx]

/-- `StarInvincibleTimer` is 0 under `InvS` (`StarPal`'s entry condition). -/
theorem invS_79F {x : Ram} (hx : InvS x) : x 0x79F = 0 := by
  obtain ⟨cs, -, hall⟩ := hx 8 (by decide)
  have h := hall (0x79F, .set [0]) (List.mem_append_left _ (by simp [invSpecs, Leaf.spec_starPal]))
  simpa [VS.mem] using h

theorem invS_cells_timers : (invSpecs.all fun L => L.cells.all fun c => c == 0x79F || !tmW c) = true := by
  native_decide

theorem keeps_timers : FnKeeps InvS timersApply := by
  refine fnKeeps_invS' fun L hL c hc => ⟨(cell_facts hL hc).1, fun x hx => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_timers L hL) c hc
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  rcases this with rfl | h
  · have h0 := invS_79F hx
    have l : ∀ a : UInt16, (a == 0x7A7 || a == 0x7A8 || a == 0x7A9 || a == 0x7AA || a == 0x7AB || a == 0x7AC ||
        a == 0x7AD || a == 0 || a == 9 || a == 0x747 || a == 0x77F) = true → ((0x79F : UInt16) == a) = false := by
      intro a ha; revert ha; bv_decide
    simp only [timersApply, rotApply, inc09, tDecN, tCtrl, l 0x7A7 rfl, l 0x7A8 rfl, l 0x7A9 rfl, l 0x7AA rfl,
      l 0x7AB rfl, l 0x7AC rfl, l 0x7AD rfl, l 0 rfl, l 9 rfl, l 0x747 rfl, l 0x77F rfl, h0, bne_self_eq_false,
      Bool.and_false, Bool.false_and, cond_false]
    cases x 0x776 &&& 1 != 0 <;> cases x 0x747 != 0 && x 0x747 - 1 != 0 <;> rfl
  · exact timersApply_out x c h

theorem keepsP_timers : FnKeeps InvQ timersApply :=
  fnKeeps_P' keeps_timers fun x => timersApply_out x 0x778 (by decide)

end Smb.Sim

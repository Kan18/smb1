import Smb.Data.ProofRom
import Smb.Sim.CtrlInSeg
import Smb.Exec.Play.Step

/-!
# `engEnd`'s idle row: `$AF67` → `$AF92` (`S = $F9`), no area-parser task

```
AF67 lda $0A; sta $0D; lda #0; sta $0C
AF6F lda $773; cmp #6; beq AF92          ($773 is not a model cell: both ways end at AF92 here)
AF76 lda $71F; bne AF8F                  (engIdle: $71F = 0)
AF7B lda $73D; cmp #$20; bmi AF92        (engIdle: bit 7 of $73D − $20 — not "$73D < $20")
AF82 …; AF8F jsr $92B0                   (not reached)
AF92 rts
```

Writes `$0D := $0A` and `$0C := 0`, both model cells (`engIdleApply`). Framework as `CtrlInSeg`: `sym_run`
(`engIdle_call`) and a box table (14 boxes).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def engIdleCode : List UInt8 := smbPrg% 0xAF67 27

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem engIdle_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xAF67 ≤ a && a ≤ 0xAF81) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x2F67 engIdleCode) (hI : (p &&& 4 == 0) = false)
    (h71F : ram 0x71F = 0) (h73D : (ram 0x73D - 0x20) &&& 0x80 ≠ 0) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xAF67, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAF92, a', x', y', 0xF9, p'⟩, engIdleApply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, engIdleCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xAF67, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI, h71F] until [0xAF92, 0xAF82]
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    first
      | call_finish [engIdleApply]
      | (exfalso; revert h73D; bv_decide (config := { enums := false }))

def textEI : String := "entry AF67 F9\nexit AF92\ntrack 0 f\ntrack 71f\ntrack 73d\ncell 71f 0\ncell 73d 0-1f a0-ff\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cEI : Config.C := Config.parse textEI
def tabEI : Table := cEI.tableWith G0 Smb.prg
def s73D : VS := .set (((List.range 256).filter fun n => n < 0x20 || 0xA0 ≤ n).map Nat.toUInt8)
def entryEI : Box := { pc := 0xAF67, s := 0xF9, a := .top, x := .top, y := .top, p := pI, cells := [(0x71F, .set [0]), (0x73D, s73D)] }

def checkEI : Bool :=
  checkM Slice.rom cEI.exitFn cEI.protFn G0 tabEI && cEI.exit == [0xAF92] && cEI.prot.isEmpty &&
  entryIn G0 tabEI entryEI && allBoxes tabEI segBoxOk

theorem checkEI_ok : checkEI = true := by native_decide

theorem rom_ei : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2F67 engIdleCode = true := by native_decide

theorem s73D_all : (List.range 256).all (fun n => !((n.toUInt8 - 0x20) &&& 0x80 != 0) || s73D.mem n.toUInt8) = true := by
  native_decide

theorem s73D_mem (v : UInt8) (h : (v - 0x20) &&& 0x80 ≠ 0) : s73D.mem v = true := by
  have := List.all_eq_true.mp s73D_all v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at this
  cases hm : s73D.mem v
  · rw [hm, Bool.or_false] at this
    exact absurd (by simpa using this : (v - 0x20) &&& 0x80 = 0) h
  · rfl

set_option maxRecDepth 100000 in
theorem engIdle_seg :
    SegOk (fun c => At 0xAF67 0xF9 c ∧ (c.p.ram 0x71F = 0 ∧ (c.p.ram 0x73D - 0x20) &&& 0x80 ≠ 0))
      (fun a => !(tabEI.at a).isEmpty) 0xAF92
      (fun c c' => At 0xAF92 0xF9 c' ∧ Agree Junk c'.p.ram (engIdleApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkEI_ok
  simp only [checkEI, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryEI, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem, e0]
      · exact s73D_mem _ e1
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := engIdle_call 0xAF92 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rom_ei (Nat.le_of_ble_eq_true rfl)) hI e0 e1
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAF92 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (engIdleApply t.p.ram); rw [hp]; exact fun _ _ => rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x0D) = false := by revert h1 h2; bv_decide
    have a2 : (i == 0x0C) = false := by revert h1 h2; bv_decide
    simp only [engIdleApply, a1, a2, Bool.cond_false]
    rfl

theorem dom_EI : (List.range 65536).all (fun n => !(!(tabEI.at n.toUInt16).isEmpty) || dV [0xAF67, 0xAF92] n.toUInt16) = true := by
  native_decide

theorem engIdle_respM : RespM engIdleApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [engIdleApply, e 0x0A mc, e i hi]

/-- **`engEnd`, idle row**. -/
theorem done_engIdle {Inv : Ram → Prop} (hK : FnKeeps Inv engIdleApply) :
    ∀ r, engIdle r = true → StSeg Inv r 0xAF67 0xF9 (engIdleApply r) 0xAF92 0xF9 := fun r hr =>
  fn_stage (C := fun x => x 0x71F = 0 ∧ (x 0x73D - 0x20) &&& 0x80 ≠ 0) engIdle_seg (dom_of_all dom_EI)
    engIdle_respM hK fun x ha _ => by
      simp only [engIdle, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hr
      exact ⟨(ha 0x71F mc).trans hr.1, by rw [ha 0x73D mc]; exact hr.2⟩

theorem invS_cells_ei : (invSpecs.all fun L => L.cells.all fun c => c != 0x0C && c != 0x0D) = true := by
  native_decide

theorem keeps_engIdle : FnKeeps InvS engIdleApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_ei L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x0C) = false := by simpa using this.1
  have a2 : (c == 0x0D) = false := by simpa using this.2
  simp only [engIdleApply, a1, a2, Bool.cond_false]

end Smb.Sim

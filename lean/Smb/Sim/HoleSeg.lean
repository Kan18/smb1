import Smb.Data.ProofRom
import Smb.Sim.CtrlInSeg

/-!
# `PlayerHole` `$B15D` → `rts` → `$AEF6` (`S = $F7` → `$F9`), Mario not below the screen

`hole_call` (`Plain`): from `$B15D` with the return address `$AEF5` at `$1F8`/`$1F9` and `holeNear ram`, the run
reaches `$AEF6` with RAM `holeApply ram`. The box table's entry pins `$B5` to the values with `holeNear`, so the
pit and cloud-exit paths (`$B5 ≥ 2`; they read the sound cell `$7B1`, outside the model) are not in it; they stay
the hypothesis `Segs.holeFar`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def holeCode : List UInt8 := smbPrg% 0xB15D 34

theorem near_flag (v : UInt8) (h : ((v - 2) &&& 0x80 != 0) = true) : (v + 254 &&& 128 == 0) = false := by
  revert h; simp only [bne]; bv_decide

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem hole_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xB15D ≤ a && a ≤ 0xB17E || a == 0xB1BA) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x315D holeCode) (hrts : prg 0x31BA = 0x60) (hI : (p &&& 4 == 0) = false)
    (hlo : ram 0x1F8 = 0xF5) (hhi : ram 0x1F9 = 0xAE) (hn : ((ram 0xB5 - 2) &&& 0x80 != 0) = true) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB15D, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, holeApply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, holeCode, UInt16.reduceAdd] at hcode
  have hn' := near_flag _ hn
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB15D, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hrts, hI, hn', hlo, hhi] until [0xAEF6, 0xB17F]
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    call_finish [holeApply, holeAttr]

def nearVS : VS := .set (((List.range 256).filter fun n => (n.toUInt8 - 2) &&& 0x80 != 0).map Nat.toUInt8)

theorem nearVS_all : (List.range 256).all (fun n => !((n.toUInt8 - 2) &&& 0x80 != 0) || nearVS.mem n.toUInt8) = true := by
  native_decide

theorem nearVS_mem (v : UInt8) (h : ((v - 2) &&& 0x80 != 0) = true) : nearVS.mem v = true := by
  have := List.all_eq_true.mp nearVS_all v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex, h] at this
  simpa using this

def textHole : String := "entry B15D F7\nexit AEF6\ntrack 1e0 1ff\ncell 1f8 f5\ncell 1f9 ae\ntrack b5\ncell b5 0-1 82-ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cHole : Config.C := Config.parse textHole
def tabHole : Table := cHole.tableWith G0 Smb.prg
def entryHole : Box := { pc := 0xB15D, s := 0xF7, a := .top, x := .top, y := .top, p := pI, cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0xB5, nearVS)] }

def checkHole : Bool :=
  checkM Slice.rom cHole.exitFn cHole.protFn G0 tabHole && cHole.exit == [0xAEF6] && cHole.prot.isEmpty &&
  entryIn G0 tabHole entryHole && allBoxes tabHole segBoxOk

theorem checkHole_ok : checkHole = true := by native_decide

theorem rom_hole : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x315D holeCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x31BA [0x60] = true := by native_decide

theorem hole_seg :
    SegOk (fun c => At 0xB15D 0xF7 c ∧ (c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE ∧ holeNear c.p.ram = true))
      (fun a => !(tabHole.at a).isEmpty) 0xAEF6
      (fun c c' => At 0xAEF6 0xF9 c' ∧ Agree Junk c'.p.ram (holeApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkHole_ok
  simp only [checkHole, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hlo, hhi, hn⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryHole, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, hlo]
      · simp [VS.mem, hhi]
      · exact nearVS_mem _ hn
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hlo, hhi, hn⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := hole_call 0xAEF6 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rom_hole.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rom_hole.2 (Nat.le_of_ble_eq_true rfl)).1
    hI hlo hhi hn
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAEF6 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (holeApply t.p.ram); rw [hp]; exact fun _ _ => rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x3C4) = false := by revert h1 h2; bv_decide
    simp only [holeApply, a1, Bool.false_and, Bool.cond_false]
    rfl

theorem dom_Hole : (List.range 65536).all (fun n => !(!(tabHole.at n.toUInt16).isEmpty) || dV [0xB15D, 0xAEF6] n.toUInt16) = true := by
  native_decide

theorem hole_respM : RespM holeApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have n : (i == 0x3C4) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc (a := i) (by decide) hi |>.symm
  simp only [holeApply, n, Bool.false_and, Bool.cond_false, e i hi]

theorem done_holeNear {Inv : Ram → Prop} (hK : FnKeeps Inv holeApply) :
    ∀ r, holeNear r = true → StSeg Inv r 0xB15D 0xF7 (holeApply r) 0xAEF6 0xF9 :=
  fun r hn => fn_stage (C := fun x => x 0x1F8 = 0xF5 ∧ x 0x1F9 = 0xAE ∧ holeNear x = true) hole_seg
    (dom_of_all dom_Hole) hole_respM hK
    (fun x ha hf => ⟨hf (0x1F8, 0xF5) (by decide), hf (0x1F9, 0xAE) (by decide), by
      simp only [holeNear] at hn ⊢; rw [ha 0xB5 mc]; exact hn⟩)

theorem invS_cells_hole : (invSpecs.all fun L => L.cells.all fun c => c != 0x3C4) = true := by
  native_decide

theorem keeps_hole : FnKeeps InvS holeApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_hole L hL) c hc
  have a1 : (c == 0x3C4) = false := by simpa using this
  simp only [holeApply, a1, Bool.false_and, Bool.cond_false]

end Smb.Sim

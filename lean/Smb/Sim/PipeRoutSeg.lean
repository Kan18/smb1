import Smb.Data.ProofRom
import Smb.Sim.CoreSeg
import Smb.Sim.ScrollSeg
import Smb.Sim.RunPlay
import Smb.Routine.PipeTrans
import Smb.Exec.Game.Rout

/-!
# Universal `GameRoutines` segments for `$0E ∈ {7, 3, 4}` (`$B04A → $AEF6`)

Proves universal staged segments discharging `SegsO.rout` for three non-8 `GameRoutines` entries:
* **Routine 7 (`PlayerEntrance`, 114 TAS entries, `done_rout7`)**: covers 100% of modelled branches
  of `Smb.Exec.Game.playerEntrance F r = some r'`:
  - surface pipe rise (`$752 = 2, $758 = 0`, `$CE := $CE - 1`, `PlayerRdy` when `< $91`);
  - air drop (`$752 ≠ 2, $CE < $30`, tail-jump to `AutoControlPlayer(0)` at `$B0E9`, `S = $F7`,
    chained directly with `RunPlay.ctrl_run`);
  - ground ready (`$752 ≠ 2, $CE ≥ $30, $710 ∉ {6, 7}`, `PlayerRdy`).
* **Routine 3 (`VerticalPipeEntry`, 48 TAS entries, `done_rout3`)**: covers 100% of
  `Smb.Exec.Game.verticalPipeEntry F r` (when `F.scroll = scrollApply`): `MovePlayerYAxis (+1)`,
  `jsr ScrollHandler` (reusing `ScrollSeg.scrollHandler_call`), and `ChgAreaPipe`.
* **Routine 4 (`FlagpoleSlide`, `done_rout4`)**: covers 100% of both branches (`$1B ≠ $30` advancing
  `$0E := 5`, and `$1B = $30` tail-jumping to `AutoControlPlayer` at `$B0E9`, `S = $F7`, chained
  with `RunPlay.ctrl_run`).

Every theorem is proved universally over arbitrary devices, entry registers, and RAM using `Plain`
symbolic execution (`sym_run`) plus checked box tables (`checkM`).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open Smb.Exec.Game
open Smb.Routine.PipeTrans hiding chgAreaPipe

/-! ## Multi-case box-table segment helper -/

/-- Like `seg_of_box`, allowing a finite list of entry boxes `es` (used for complemented byte ranges
that exceed `Abs.setCap = 240`). -/
theorem seg_of_boxes_list {T : Table} {exitF prot : UInt16 → Bool} {stop : UInt16} {es : List Box}
    {Pre : Plan.Core → Prop} {Post : Plan.Core → Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true) (hex : ∀ a, a ≠ stop → exitF a = false)
    (hent : es.all (entryIn G0 T) = true) (hall : allBoxes T segBoxOk = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ ∃ e ∈ es, Holds prot G0 c.p.ram e c.p)
    (hpost : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → (Plan.Mach.run k t).p.bad = false → Code Slice.rom (Plan.Mach.run k t).p →
      (Plan.Mach.run k t).ctrl &&& 0x80 = 0 → Post t.core (Plan.Mach.run k t).core) :
    SegOk Pre (fun a => !(T.at a).isEmpty) stop Post := by
  intro δ _ t hp k hk
  obtain ⟨hc0, hn0, e, he, hh0⟩ := hpre t.core hp
  exact seg_of_box (Pre := fun c => Pre c ∧ Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Holds prot G0 c.p.ram e c.p)
    hchk hex (List.all_eq_true.mp hent e he) hall
    (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
    (fun δ' _ t' h' => hpost δ' t' h'.1)
    δ t ⟨hp, hc0, hn0, hh0⟩ k hk

private theorem u8_lt_of_not_le {a b : UInt8} (h : ¬ b ≤ a) : a < b := by revert h; bv_decide
private theorem u8_le_of_not_lt {a b : UInt8} (h : ¬ a < b) : b ≤ a := by revert h; bv_decide

private theorem ramSet_respM_const {a : UInt16} {v : UInt8} {r r' : Ram} (h : AgreeM r r') :
    AgreeM (r.set a v) (r'.set a v) := by
  intro i hi
  simp only [Ram.set]
  by_cases e : i = a
  · simp only [e, ite_true]
  · simp only [e, ite_false]; exact h i hi

/-! ## Shared ROM byte lists and value sets -/

def autoCtrlCode : List UInt8 := smbPrg% 0xB0E6 3

def vpipePreCode : List UInt8 := smbPrg% 0xB1E5 5
def vpipeScrSite : List UInt8 := smbPrg% 0xB1EA 3
def vpipeTailCode : List UInt8 :=
  smbPrg% 0xB1ED 19

def flagSlideCode : List UInt8 :=
  smbPrg% 0xB2A4 30

theorem rom_pipeRout :
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x304A grCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0E04 jumpEngineCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3069 entCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x30E6 autoCtrlCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x31E5 vpipePreCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x31EA vpipeScrSite = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x31ED vpipeTailCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3200 yCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x320B chgCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x32A4 flagSlideCode = true := by native_decide

private def vsRange (lo hi : Nat) : VS := .set ((List.range (hi - lo + 1)).map fun i => (lo + i).toUInt8)
private def vsNe2Lo : VS := .set (((List.range 0x80).filter fun n => n != 2).map Nat.toUInt8)
private def vsHi : VS := vsRange 0x80 0xFF
private def vsNe67Lo : VS := .set (((List.range 0x80).filter fun n => n != 6 && n != 7).map Nat.toUInt8)
private def vsNe30Lo : VS := .set (((List.range 0x80).filter fun n => n != 0x30).map Nat.toUInt8)
private def vsCeLt30 : VS := vsRange 0x00 0x2F
private def vsCeGe30 : VS := vsRange 0x30 0xFF

private theorem vsRange_mem_ceLt30 :
    (List.range 256).all (fun n => vsCeLt30.mem n.toUInt8 == decide (n.toUInt8 < 0x30)) = true := by native_decide
private theorem vsRange_mem_ceGe30 :
    (List.range 256).all (fun n => vsCeGe30.mem n.toUInt8 == decide (0x30 ≤ n.toUInt8)) = true := by native_decide
private theorem vsNe2Lo_mem :
    (List.range 256).all (fun n => vsNe2Lo.mem n.toUInt8 == (decide (n.toUInt8 < 0x80) && n.toUInt8 != 2)) = true := by native_decide
private theorem vsHi_mem :
    (List.range 256).all (fun n => vsHi.mem n.toUInt8 == decide (0x80 ≤ n.toUInt8)) = true := by native_decide
private theorem vsNe67Lo_mem :
    (List.range 256).all (fun n => vsNe67Lo.mem n.toUInt8 == (decide (n.toUInt8 < 0x80) && n.toUInt8 != 6 && n.toUInt8 != 7)) = true := by native_decide
private theorem vsNe30Lo_mem :
    (List.range 256).all (fun n => vsNe30Lo.mem n.toUInt8 == (decide (n.toUInt8 < 0x80) && n.toUInt8 != 0x30)) = true := by native_decide

private theorem mem_ceLt30 {v : UInt8} (h : v < 0x30) : vsCeLt30.mem v = true := by
  have ha := List.all_eq_true.mp vsRange_mem_ceLt30 v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha; simpa [h] using ha

private theorem mem_ceGe30 {v : UInt8} (h : 0x30 ≤ v) : vsCeGe30.mem v = true := by
  have ha := List.all_eq_true.mp vsRange_mem_ceGe30 v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha; simpa [h] using ha

private theorem mem_ne2Lo {v : UInt8} (h1 : v < 0x80) (h2 : v ≠ 2) : vsNe2Lo.mem v = true := by
  have ha := List.all_eq_true.mp vsNe2Lo_mem v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha
  simp only [beq_iff_eq] at ha; rw [ha]; simp [h1, h2]

private theorem mem_hi {v : UInt8} (h : 0x80 ≤ v) : vsHi.mem v = true := by
  have ha := List.all_eq_true.mp vsHi_mem v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha; simpa [h] using ha

private theorem mem_ne67Lo {v : UInt8} (h1 : v < 0x80) (h6 : v ≠ 6) (h7 : v ≠ 7) : vsNe67Lo.mem v = true := by
  have ha := List.all_eq_true.mp vsNe67Lo_mem v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha
  simp only [beq_iff_eq] at ha; rw [ha]; simp [h1, h6, h7]

private theorem mem_ne30Lo {v : UInt8} (h1 : v < 0x80) (h2 : v ≠ 0x30) : vsNe30Lo.mem v = true := by
  have ha := List.all_eq_true.mp vsNe30Lo_mem v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at ha
  simp only [beq_iff_eq] at ha; rw [ha]; simp [h1, h2]

private def pLine : String :=
  "p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"

/-! ## Routine 7a: `PlayerEntrance` pipe rise (`$0E = 7, $752 = 2, $758 = 0`, `$B04A → $AEF6`) -/

/-- Model RAM effect of Routine 7a (rising out of surface pipe). -/
def entrPipeApply (r : Ram) : Ram :=
  if r 0xCE + 0xFF < 0x91 then playerRdy (r.set 0xCE (r 0xCE + 0xFF)) else r.set 0xCE (r 0xCE + 0xFF)

/-- Exact machine RAM at `$AEF6` after Routine 7a (flat `bif` form for `call_finish`). -/
def entrPipeRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0x69 else bif i == 7 then 0xB0 else
  bif i == 0x1F6 then 0xA4 else bif i == 0x1F7 then 0xB0 else
  if r 0xCE + 0xFF < 0x91 then
    bif i == 0x758 then 0 else bif i == 0x716 then 0 else bif i == 0x752 then 0 else
    bif i == 0x33 then 1 else bif i == 0x0E then 8 else bif i == 0xCE then r 0xCE + 0xFF else r i
  else
    bif i == 0xCE then r 0xCE + 0xFF else r i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem entrPipe_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB069 ≤ a && a ≤ 0xB0E5) || (0xB200 ≤ a && a ≤ 0xB205)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hent : CodeAt prg 0x3069 entCode) (hy : CodeAt prg 0x3200 yCode)
    (hI : (p &&& 4 == 0) = false)
    (h0E : ram 0x0E = 7) (h752 : ram 0x752 = 2) (h758 : ram 0x758 = 0)
    (hf8 : ram 0x1F8 = 0xF5) (hf9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 50)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, entrPipeRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, entCode, yCode, UInt16.reduceAdd] at hgr hje hent hy
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 50)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hent, hy, hI, h0E, h752, h758, hf8, hf9] until 0xAEF6
  all_goals
    intros
    clear hgr hje hent hy
    subst hrun
    subst_vars
    call_finish [entrPipeRam]

theorem entrPipeRam_agree (ram : Ram) : Agree Junk (entrPipeRam ram) (entrPipeApply ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
  simp only [entrPipeRam, entrPipeApply, e1, e2, e3, e4, e5, e6, Bool.cond_false]
  by_cases hc : ram 0xCE + 0xFF < 0x91
  · simp only [hc, ite_true, playerRdy, Ram.set]
    by_cases c1 : i = 0x758; · simp [c1]
    by_cases c2 : i = 0x716; · simp [c2]
    by_cases c3 : i = 0x752; · simp [c3]
    by_cases c4 : i = 0x33; · simp [c4]
    by_cases c5 : i = 0x0E; · simp [c5]
    by_cases c6 : i = 0xCE; · simp [c6]
    simp [c1, c2, c3, c4, c5, c6]
  · simp only [hc, ite_false, Ram.set]
    by_cases c6 : i = 0xCE <;> simp [c6]

theorem entrPipeRam_above (ram : Ram) : Above 0xF9 ram (entrPipeRam ram) := by
  intro i h1 h2
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ (i == 0xCE) = false ∧ (i == 0x0E) = false ∧
      (i == 0x33) = false ∧ (i == 0x752) = false ∧ (i == 0x716) = false ∧ (i == 0x758) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := a
  simp only [entrPipeRam, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, Bool.cond_false, ite_self]

def textEntrPipe : String :=
  "entry B04A F7\nexit AEF6\ntrack 1e0 1ff\ntrack 0 f\ntrack ce\ntrack 752\ntrack 758\ncell e 7\ncell 752 2\ncell 758 0\ncell 1f8 f5\ncell 1f9 ae\n" ++ pLine
def cEntrPipe : Config.C := Config.parse textEntrPipe
def tabEntrPipe : Table := cEntrPipe.tableWith G0 Smb.prg
def entryEntrPipe : Box :=
  { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
    cells := [(0x0E, .set [7]), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x752, .set [2]), (0x758, .set [0])] }

def checkEntrPipe : Bool :=
  checkM Slice.rom cEntrPipe.exitFn cEntrPipe.protFn G0 tabEntrPipe && cEntrPipe.exit == [0xAEF6] &&
  cEntrPipe.prot.isEmpty && entryIn G0 tabEntrPipe entryEntrPipe && allBoxes tabEntrPipe segBoxOk

theorem checkEntrPipe_ok : checkEntrPipe = true := by native_decide
theorem dom_EntrPipe : (List.range 65536).all (fun n => !(!(tabEntrPipe.at n.toUInt16).isEmpty) || dV [0xB04A, 0xAEF6] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem entrPipe_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 7 ∧ c.p.ram 0x752 = 2 ∧ c.p.ram 0x758 = 0 ∧
        c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE))
      (fun a => !(tabEntrPipe.at a).isEmpty) 0xAEF6
      (fun c c' => At 0xAEF6 0xF9 c' ∧ Agree Junk c'.p.ram (entrPipeApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkEntrPipe_ok
  simp only [checkEntrPipe, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1, e2, ef8, ef9⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryEntrPipe, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [VS.mem, e0, e1, e2, ef8, ef9]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1, e2, ef8, ef9⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, rent, -, -, -, -, ry, -, -⟩ := rom_pipeRout
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := entrPipe_call 0xAEF6 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rent (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc ry (Nat.le_of_ble_eq_true rfl))
    hI e0 e1 e2 ef8 ef9
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAEF6 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (entrPipeApply t.p.ram); rw [hp]; exact entrPipeRam_agree _
  · show Above 0xF9 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact entrPipeRam_above _

theorem playerRdy_respM : RespM playerRdy := fun _ _ h =>
  ramSet_respM_const (ramSet_respM_const (ramSet_respM_const (ramSet_respM_const (ramSet_respM_const h))))

theorem entrPipeApply_respM : RespM entrPipeApply := by
  intro r r' h i hi
  have hce : r 0xCE = r' 0xCE := h 0xCE mc
  have hset : AgreeM (r.set 0xCE (r' 0xCE + 0xFF)) (r'.set 0xCE (r' 0xCE + 0xFF)) :=
    ramSet_respM_const h
  by_cases hc : r' 0xCE + 0xFF < 0x91
  · simp only [entrPipeApply, hce, hc, ite_true]
    exact playerRdy_respM _ _ hset i hi
  · simp only [entrPipeApply, hce, hc, ite_false]
    exact hset i hi

set_option maxRecDepth 100000 in
theorem done_entrPipe {Inv : Ram → Prop} (hK : FnKeeps Inv entrPipeApply) (r : Ram)
    (h0E : r 0x0E = 7) (h752 : r 0x752 = 2) (h758 : r 0x758 = 0) :
    StSeg Inv r 0xB04A 0xF7 (entrPipeApply r) 0xAEF6 0xF9 :=
  fn_stage (C := fun x => x 0x0E = 7 ∧ x 0x752 = 2 ∧ x 0x758 = 0 ∧ x 0x1F8 = 0xF5 ∧ x 0x1F9 = 0xAE)
    entrPipe_seg (dom_of_all dom_EntrPipe) entrPipeApply_respM hK
    fun x ha hfr => ⟨(ha 0x0E mc).trans h0E, (ha 0x752 mc).trans h752, (ha 0x758 mc).trans h758,
      hfr (0x1F8, 0xF5) (by decide), hfr (0x1F9, 0xAE) (by decide)⟩

/-! ## Routine 7b: `PlayerEntrance` air drop (`$0E = 7, $752 ≠ 2, $CE < $30`, `$B04A → $B0E9`) -/

def entrAirApply (r : Ram) : Ram := r.set 0x6FC 0

def entrAirRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0x69 else bif i == 7 then 0xB0 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else entrAirApply r i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem entrAir_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB069 ≤ a && a ≤ 0xB0E8)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hent : CodeAt prg 0x3069 entCode) (hac : CodeAt prg 0x30E6 autoCtrlCode)
    (hI : (p &&& 4 == 0) = false)
    (h0E : ram 0x0E = 7) (h752 : ram 0x752 ≠ 2) (hce : ram 0xCE < 0x30) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB0E9, a', x', y', 0xF7, p'⟩, entrAirRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, entCode, autoCtrlCode, UInt16.reduceAdd] at hgr hje hent hac
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hent, hac, hI, h0E] until 0xB0E9
  all_goals
    intros
    clear hgr hje hent hac
    subst hrun
    subst_vars
    call_finish [entrAirRam, entrAirApply, Ram.set]

theorem entrAirRam_agree (ram : Ram) : Agree Junk (entrAirRam ram) (entrAirApply ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
  simp only [entrAirRam, e1, e2, e3, e4, e5, e6, Bool.cond_false]

theorem entrAirRam_above (ram : Ram) : Above 0xF7 ram (entrAirRam ram) := by
  intro i h1 h2
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ i ≠ 0x6FC := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := a
  simp only [entrAirRam, entrAirApply, Ram.set, e1, e2, e3, e4, e5, e6, e7, Bool.cond_false, ite_false]

def textEntrAir : String :=
  "entry B04A F7\nexit B0E9\ntrack 1e0 1ff\ntrack 0 f\ntrack ce\ntrack 752\nsplitcb 752 8000 ffff 80\ncell e 7\ncell ce 0-2f\ncase 752=0-1,3-7f\ncase 752=80-ff\n" ++ pLine
def cEntrAir : Config.C := Config.parse textEntrAir
def tabEntrAir : Table := cEntrAir.tableWith G0 Smb.prg
def entriesEntrAir : List Box :=
  [{ pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeLt30), (0x752, vsNe2Lo)] },
   { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeLt30), (0x752, vsHi)] }]

def checkEntrAir : Bool :=
  checkM Slice.rom cEntrAir.exitFn cEntrAir.protFn G0 tabEntrAir && cEntrAir.exit == [0xB0E9] &&
  cEntrAir.prot.isEmpty && entriesEntrAir.all (entryIn G0 tabEntrAir) && allBoxes tabEntrAir segBoxOk

theorem checkEntrAir_ok : checkEntrAir = true := by native_decide
theorem dom_EntrAir : (List.range 65536).all (fun n => !(!(tabEntrAir.at n.toUInt16).isEmpty) || dV [0xB04A, 0xB0E9] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem entrAir_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 7 ∧ c.p.ram 0x752 ≠ 2 ∧ c.p.ram 0xCE < 0x30))
      (fun a => !(tabEntrAir.at a).isEmpty) 0xB0E9
      (fun c c' => At 0xB0E9 0xF7 c' ∧ Agree Junk c'.p.ram (entrAirApply c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkEntrAir_ok
  simp only [checkEntrAir, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_boxes_list h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1, e2⟩
    refine ⟨hat.code, hat.nmiOff, ?_⟩
    by_cases hhi : 0x80 ≤ c.p.ram 0x752
    · refine ⟨entriesEntrAir[1], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrAir, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceLt30 e2
        · exact mem_hi hhi
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
    · have hlo : c.p.ram 0x752 < 0x80 := u8_lt_of_not_le hhi
      refine ⟨entriesEntrAir[0], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrAir, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceLt30 e2
        · exact mem_ne2Lo hlo e1
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1, e2⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, rent, rac, -, -, -, -, -, -⟩ := rom_pipeRout
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := entrAir_call 0xB0E9 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rent (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rac (Nat.le_of_ble_eq_true rfl))
    hI e0 e1 e2
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB0E9 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (entrAirApply t.p.ram); rw [hp]; exact entrAirRam_agree _
  · show Above 0xF7 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact entrAirRam_above _

theorem entrAirApply_respM : RespM entrAirApply := fun _ _ h => ramSet_respM_const h

set_option maxRecDepth 100000 in
theorem done_entrAirPre {Inv : Ram → Prop} (hK : FnKeeps Inv entrAirApply) (r : Ram)
    (h0E : r 0x0E = 7) (h752 : r 0x752 ≠ 2) (hce : r 0xCE < 0x30) :
    StSeg Inv r 0xB04A 0xF7 (entrAirApply r) 0xB0E9 0xF7 :=
  fn_stage (C := fun x => x 0x0E = 7 ∧ x 0x752 ≠ 2 ∧ x 0xCE < 0x30)
    entrAir_seg (dom_of_all dom_EntrAir) entrAirApply_respM hK
    fun x ha _ => ⟨(ha 0x0E mc).trans h0E, by rw [ha 0x752 mc]; exact h752, by rw [ha 0xCE mc]; exact hce⟩

/-! ## Routine 7c: `PlayerEntrance` ground ready (`$0E = 7, $752 ≠ 2, $CE ≥ $30, $710 ∉ {6, 7}`, `$B04A → $AEF6`) -/

def entrGroundRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0x69 else bif i == 7 then 0xB0 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else playerRdy r i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem entrGround_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB069 ≤ a && a ≤ 0xB0E5)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hent : CodeAt prg 0x3069 entCode) (hI : (p &&& 4 == 0) = false)
    (h0E : ram 0x0E = 7) (h752 : ram 0x752 ≠ 2) (hce : 0x30 ≤ ram 0xCE)
    (h6 : ram 0x710 ≠ 6) (h7 : ram 0x710 ≠ 7)
    (hf8 : ram 0x1F8 = 0xF5) (hf9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, entrGroundRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, entCode, UInt16.reduceAdd] at hgr hje hent
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hent, hI, h0E, hf8, hf9] until 0xAEF6
  all_goals
    intros
    clear hgr hje hent
    subst hrun
    subst_vars
    call_finish [entrGroundRam, playerRdy, Ram.set]

theorem entrGroundRam_agree (ram : Ram) : Agree Junk (entrGroundRam ram) (playerRdy ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
  simp only [entrGroundRam, e1, e2, e3, e4, e5, e6, Bool.cond_false]

theorem entrGroundRam_above (ram : Ram) : Above 0xF9 ram (entrGroundRam ram) := by
  intro i h1 h2
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ i ≠ 0x0E ∧
      i ≠ 0x33 ∧ i ≠ 0x752 ∧ i ≠ 0x716 ∧ i ≠ 0x758 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := a
  simp only [entrGroundRam, playerRdy, Ram.set,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Bool.cond_false, ite_false]

def textEntrGround : String :=
  "entry B04A F7\nexit AEF6\ntrack 1e0 1ff\ntrack 0 f\ntrack ce\ntrack 752\ntrack 710\nsplitcb 752 8000 ffff 80\nsplitcb 710 8000 ffff 80\ncell e 7\ncell ce 30-ff\ncell 1f8 f5\ncell 1f9 ae\ncase 752=0-1,3-7f 710=0-5,8-7f\ncase 752=0-1,3-7f 710=80-ff\ncase 752=80-ff 710=0-5,8-7f\ncase 752=80-ff 710=80-ff\n" ++ pLine
def cEntrGround : Config.C := Config.parse textEntrGround
def tabEntrGround : Table := cEntrGround.tableWith G0 Smb.prg
def entriesEntrGround : List Box :=
  [{ pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeGe30), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]),
               (0x710, vsNe67Lo), (0x752, vsNe2Lo)] },
   { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeGe30), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]),
               (0x710, vsHi), (0x752, vsNe2Lo)] },
   { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeGe30), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]),
               (0x710, vsNe67Lo), (0x752, vsHi)] },
   { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [7]), (0xCE, vsCeGe30), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]),
               (0x710, vsHi), (0x752, vsHi)] }]

def checkEntrGround : Bool :=
  checkM Slice.rom cEntrGround.exitFn cEntrGround.protFn G0 tabEntrGround && cEntrGround.exit == [0xAEF6] &&
  cEntrGround.prot.isEmpty && entriesEntrGround.all (entryIn G0 tabEntrGround) && allBoxes tabEntrGround segBoxOk

theorem checkEntrGround_ok : checkEntrGround = true := by native_decide
theorem dom_EntrGround : (List.range 65536).all (fun n => !(!(tabEntrGround.at n.toUInt16).isEmpty) || dV [0xB04A, 0xAEF6] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem entrGround_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 7 ∧ c.p.ram 0x752 ≠ 2 ∧ 0x30 ≤ c.p.ram 0xCE ∧
        c.p.ram 0x710 ≠ 6 ∧ c.p.ram 0x710 ≠ 7 ∧ c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE))
      (fun a => !(tabEntrGround.at a).isEmpty) 0xAEF6
      (fun c c' => At 0xAEF6 0xF9 c' ∧ Agree Junk c'.p.ram (playerRdy c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkEntrGround_ok
  simp only [checkEntrGround, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_boxes_list h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e752, ece, e6, e7, ef8, ef9⟩
    refine ⟨hat.code, hat.nmiOff, ?_⟩
    by_cases h52 : 0x80 ≤ c.p.ram 0x752 <;> by_cases h10 : 0x80 ≤ c.p.ram 0x710
    · refine ⟨entriesEntrGround[3], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrGround, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceGe30 ece
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
        · exact mem_hi h10
        · exact mem_hi h52
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
    · refine ⟨entriesEntrGround[2], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrGround, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceGe30 ece
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
        · exact mem_ne67Lo (u8_lt_of_not_le h10) e6 e7
        · exact mem_hi h52
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
    · refine ⟨entriesEntrGround[1], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrGround, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceGe30 ece
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
        · exact mem_hi h10
        · exact mem_ne2Lo (u8_lt_of_not_le h52) e752
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
    · refine ⟨entriesEntrGround[0], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesEntrGround, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ceGe30 ece
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
        · exact mem_ne67Lo (u8_lt_of_not_le h10) e6 e7
        · exact mem_ne2Lo (u8_lt_of_not_le h52) e752
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e752, ece, e6, e7, ef8, ef9⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, rent, -, -, -, -, -, -, -⟩ := rom_pipeRout
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := entrGround_call 0xAEF6 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rent (Nat.le_of_ble_eq_true rfl)) hI e0 e752 ece e6 e7 ef8 ef9
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAEF6 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (playerRdy t.p.ram); rw [hp]; exact entrGroundRam_agree _
  · show Above 0xF9 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact entrGroundRam_above _

set_option maxRecDepth 100000 in
theorem done_entrGround {Inv : Ram → Prop} (hK : FnKeeps Inv playerRdy) (r : Ram)
    (h0E : r 0x0E = 7) (h752 : r 0x752 ≠ 2) (hce : 0x30 ≤ r 0xCE) (h6 : r 0x710 ≠ 6) (h7 : r 0x710 ≠ 7) :
    StSeg Inv r 0xB04A 0xF7 (playerRdy r) 0xAEF6 0xF9 :=
  fn_stage (C := fun x => x 0x0E = 7 ∧ x 0x752 ≠ 2 ∧ 0x30 ≤ x 0xCE ∧ x 0x710 ≠ 6 ∧ x 0x710 ≠ 7 ∧ x 0x1F8 = 0xF5 ∧ x 0x1F9 = 0xAE)
    entrGround_seg (dom_of_all dom_EntrGround) playerRdy_respM hK
    fun x ha hfr => ⟨(ha 0x0E mc).trans h0E, by rw [ha 0x752 mc]; exact h752,
      by rw [ha 0xCE mc]; exact hce, by rw [ha 0x710 mc]; exact h6, by rw [ha 0x710 mc]; exact h7,
      hfr (0x1F8, 0xF5) (by decide), hfr (0x1F9, 0xAE) (by decide)⟩

/-- **Unified universal Routine 7 (`PlayerEntrance`, 114 TAS entries)**: covers 100% of every state
where `Exec.Game.playerEntrance F r = some r'`, in `RunC` form over `VR` from `$B04A` to `$AEF6`. -/
theorem done_rout7 {Inv E₀ E₁ E₂ : Ram → Prop} {F : Fns} (H : Hyps Inv E₀ E₁ E₂ F)
    (hKp : FnKeeps Inv entrPipeApply) (hKa : FnKeeps Inv entrAirApply) (hKg : FnKeeps Inv playerRdy)
    {r r' : Ram} (h0E : r 0x0E = 7) (hpe : playerEntrance F r = some r') :
    RunC (Stage Inv r 0xB04A 0xF7) VR 0xAEF6 (Stage Inv r' 0xAEF6 0xF9) := by
  unfold playerEntrance at hpe
  by_cases h52 : r 0x752 = 2
  · simp only [h52, ite_true] at hpe
    by_cases h58 : r 0x758 = 0
    · simp only [ne_eq, h58, not_true_eq_false, ite_false] at hpe
      injection hpe with hr'
      have heq : r' = entrPipeApply r := by
        rw [← hr']
        have hself : (r.set 0xCE (r 0xCE + 0xFF)) 0xCE = r 0xCE + 0xFF := by simp [Ram.set]
        rw [hself]
        rfl
      rw [heq]
      exact (Run.toC (done_entrPipe hKp r h0E h52 h58)).dom (by decide)
    · simp only [ne_eq, h58, not_false_eq_true, ite_true] at hpe; cases hpe
  · simp only [h52, ite_false] at hpe
    by_cases hce : r 0xCE < 0x30
    · simp only [hce, ite_true] at hpe
      injection hpe with hr'
      rw [← hr']
      have h1 := Run.toC (done_entrAirPre hKa r h0E h52 hce)
      have h2 := ctrl_run H (r.set 0x6FC 0)
      exact (h1.then h2).dom (by decide)
    · simp only [hce, ite_false] at hpe
      by_cases h10 : r 0x710 = 6 ∨ r 0x710 = 7
      · simp only [h10, ite_true] at hpe; cases hpe
      · simp only [h10, ite_false] at hpe
        injection hpe with hr'
        rw [← hr']
        obtain ⟨h6, h7⟩ := not_or.mp h10
        exact (Run.toC (done_entrGround hKg r h0E h52 (u8_le_of_not_lt hce) h6 h7)).dom (by decide)

/-! ## Routine 3: `VerticalPipeEntry` (`$0E = 3`, `$B04A → $AEF6`, 48 TAS entries) -/

/-- Exact `vpipe` model function (`verticalPipeEntry` with `F.scroll = scrollApply`). -/
def vpipeApply (r : Ram) : Ram :=
  let y : UInt8 := if r 0x6D6 ≠ 0 then 0 else if r 0x74E = 3 then 2 else 1
  chgAreaPipe y (scrollApply (r.set 0xCE (r 0xCE + 1)))

theorem vpipeApply_eq {F : Fns} (hs : F.scroll = scrollApply) (r : Ram) :
    verticalPipeEntry F r = vpipeApply r := by
  simp only [verticalPipeEntry, vpipeApply, hs]

/-- RAM at `$B1EA` after `JumpEngine` ($0E=3) + `MovePlayerYAxis (+1)`. -/
def vpipePreRam (ram : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0xE5 else bif i == 7 then 0xB1 else
  bif i == 0x1F6 then 0xE9 else bif i == 0x1F7 then 0xB1 else
  bif i == 0xCE then ram 0xCE + 1 else ram i

/-- RAM after `jsr $AF93` at `$B1EA` pushes return address `$B1EC`. -/
def jsrVP (ram : Ram) : Ram := fun i =>
  bif i == 0x1F6 then 0xEC else bif i == 0x1F7 then 0xB1 else ram i

/-- Exact machine RAM at `$AEF6` after `VerticalPipeEntry`. -/
def vpipeRam (ram : Ram) : Ram :=
  let s := scrollRam 0xF5 (jsrVP (vpipePreRam ram))
  let y : UInt8 := if s 0x6D6 ≠ 0 then 0 else if s 0x74E = 3 then 2 else 1
  chgAreaPipe y s

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem vpipePre_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB1E5 ≤ a && a ≤ 0xB1E9) || (0xB200 ≤ a && a ≤ 0xB205)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hvp : CodeAt prg 0x31E5 vpipePreCode) (hy : CodeAt prg 0x3200 yCode)
    (hI : (p &&& 4 == 0) = false) (h0E : ram 0x0E = 3) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 35)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB1EA, a', x', y', 0xF7, p'⟩, vpipePreRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, vpipePreCode, yCode, UInt16.reduceAdd] at hgr hje hvp hy
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 35)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hvp, hy, hI, h0E] until 0xB1EA
  all_goals
    intros
    clear hgr hje hvp hy
    subst hrun
    subst_vars
    call_finish [vpipePreRam]

section
attribute [local irreducible] scrollRam

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem vpipeScr_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0xB1EA ≤ a && a ≤ 0xB1EC) || (0xAF93 ≤ a && a ≤ 0xB033) || (0xB038 ≤ a && a ≤ 0xB049) ||
      (0xF1F6 ≤ a && a ≤ 0xF22A) || (0xF26D ≤ a && a ≤ 0xF281)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hsite : CodeAt prg 0x31EA vpipeScrSite) (hrts : prg 0x3033 = 0x60) (hcode : CodeAt prg 0x2F93 scrollCode)
    (htab : CodeAt prg 0x71E3 xOffscreenBitsData) (hgcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB1EA, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB1ED, a', x', y', 0xF7, p'⟩, scrollRam 0xF5 (jsrVP ram), prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, vpipeScrSite, UInt16.reduceAdd] at hsite
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB1EA, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hsite, hrts, hI, scrollRam_1F6, scrollRam_1F7] until 0xB1ED calls [scrollHandler_call]
  all_goals
    intros
    clear hsite hcode htab hgcode hdcode
    subst hrun
    subst_vars
    call_finish [jsrVP, scrollRam_1F6, scrollRam_1F7]

end

/-- Flat `bif` form of `chgAreaPipe` for `call_finish` / `bv_decide`. -/
def chgFlat (y : UInt8) (r : Ram) : Ram := fun i =>
  if r 0x6DE - 1 = 0 then
    bif i == 0x722 then 0 else bif i == 0x772 then 0 else bif i == 0x774 then r 0x774 + 1 else
    bif i == 0x752 then y else bif i == 0x6DE then 0 else r i
  else
    bif i == 0x6DE then r 0x6DE - 1 else r i

theorem chgFlat_eq (y : UInt8) (r : Ram) : chgFlat y r = chgAreaPipe y r := by
  funext i
  simp only [chgFlat, chgAreaPipe]
  by_cases hz : r 0x6DE - 1 = 0
  · simp only [hz, ite_true, chgAreaMode, Ram.set]
    have h774_752 : ((0x774 : UInt16) = 0x752) = false := by decide
    have h774_6de : ((0x774 : UInt16) = 0x6DE) = false := by decide
    simp only [h774_752, h774_6de]
    by_cases c1 : i = 0x722; · simp [c1]
    by_cases c2 : i = 0x772; · simp [c2]
    by_cases c3 : i = 0x774; · simp [c3]
    by_cases c4 : i = 0x752; · simp [c4]
    by_cases c5 : i = 0x6DE; · simp [c5]
    simp [c1, c2, c3, c4, c5]
  · simp only [hz, ite_false, Ram.set]
    by_cases c5 : i = 0x6DE <;> simp [c5]

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem vpipeTail_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0xB1ED ≤ a && a ≤ 0xB1FF) || (0xB20B ≤ a && a ≤ 0xB21E)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (htl : CodeAt prg 0x31ED vpipeTailCode) (hchg : CodeAt prg 0x320B chgCode)
    (hI : (p &&& 4 == 0) = false) (hf8 : ram 0x1F8 = 0xF5) (hf9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB1ED, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩,
        chgFlat (if ram 0x6D6 ≠ 0 then 0 else if ram 0x74E = 3 then 2 else 1) ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, vpipeTailCode, chgCode, UInt16.reduceAdd] at htl hchg
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB1ED, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [htl, hchg, hI, hf8, hf9] until 0xAEF6
  all_goals
    intros
    clear htl hchg
    subst hrun
    subst_vars
    call_finish [chgFlat]

private theorem scrollRam_1F8 (r : Ram) : scrollRam 0xF5 r 0x1F8 = r 0x1F8 := by sym_exec [scrollRam, gxoRam, scrMid]
private theorem scrollRam_1F9 (r : Ram) : scrollRam 0xF5 r 0x1F9 = r 0x1F9 := by sym_exec [scrollRam, gxoRam, scrMid]
private theorem scrollRam_6D6 (r : Ram) : scrollRam 0xF5 r 0x6D6 = r 0x6D6 := by sym_exec [scrollRam, gxoRam, scrMid]
private theorem scrollRam_74E (r : Ram) : scrollRam 0xF5 r 0x74E = r 0x74E := by sym_exec [scrollRam, gxoRam, scrMid]

theorem vpipe_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB1E5 ≤ a && a ≤ 0xB21E) || (0xAF93 ≤ a && a ≤ 0xB033) || (0xB038 ≤ a && a ≤ 0xB049) ||
      (0xF1F6 ≤ a && a ≤ 0xF22A) || (0xF26D ≤ a && a ≤ 0xF281)) = true → a ≠ stop)
    (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hvp : CodeAt prg 0x31E5 vpipePreCode) (hsite : CodeAt prg 0x31EA vpipeScrSite)
    (htl : CodeAt prg 0x31ED vpipeTailCode) (hy : CodeAt prg 0x3200 yCode) (hchg : CodeAt prg 0x320B chgCode)
    (hrts : prg 0x3033 = 0x60) (hcode : CodeAt prg 0x2F93 scrollCode)
    (htab : CodeAt prg 0x71E3 xOffscreenBitsData) (hgcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode)
    (hI : (p &&& 4 == 0) = false) (h0E : ram 0x0E = 3)
    (hf8 : ram 0x1F8 = 0xF5) (hf9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop 285).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop j).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, vpipeRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  obtain ⟨j1, a1, x1, y1, p1, c1, e1, hI1⟩ := vpipePre_call stop
    (fun z hz => hstop z (by revert hz; bv_decide)) 250 a x y p ram prg cyc bad hgr hje hvp hy hI h0E
  obtain ⟨j2, a2, x2, y2, p2, c2, e2, hI2⟩ := vpipeScr_call stop
    (fun z hz => hstop z (by revert hz; bv_decide)) (j1 + 30) a1 x1 y1 p1 (vpipePreRam ram) prg c1 bad
    hsite hrts hcode htab hgcode hdcode hI1
  have sf8 : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x1F8 = 0xF5 := by
    rw [scrollRam_1F8]; simp [jsrVP, vpipePreRam, hf8]
  have sf9 : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x1F9 = 0xAE := by
    rw [scrollRam_1F9]; simp [jsrVP, vpipePreRam, hf9]
  obtain ⟨j3, a3, x3, y3, p3, c3, e3, hI3⟩ := vpipeTail_call stop
    (fun z hz => hstop z (by revert hz; bv_decide)) (j2 + j1) a2 x2 y2 p2
    (scrollRam 0xF5 (jsrVP (vpipePreRam ram))) prg c2 bad htl hchg hI2 sf8 sf9
  refine ⟨j3 + (j2 + j1), a3, x3, y3, p3, c3, ?_, hI3⟩
  have h1' : j1 + 250 = j1 + 30 + 220 := by omega
  have h2' : j2 + (j1 + 30) = j2 + j1 + 30 := by omega
  rw [show (285 : Nat) = 250 + 35 from rfl, e1, h1', e2, h2', e3, chgFlat_eq]
  rfl

private theorem scrollRam_jsrVP_agree (ram : Ram) :
    Agree Junk (scrollRam 0xF5 (jsrVP (vpipePreRam ram))) (scrollApply (ram.set 0xCE (ram 0xCE + 1))) := by
  intro i hi
  have hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9))) = false := by
    simp only [Junk] at hi; revert hi; bv_decide
  simp only [scrollApply, hj, Bool.cond_false]
  apply scrollRam_congr
  · intro a ha
    simp only [scrReads, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
        (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
      simp only [Junk] at hi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
    simp only [jsrVP, vpipePreRam, Ram.set, e1, e2, e3, e4, e5, e6, Bool.cond_false]
    by_cases hce : i = 0xCE
    · subst hce; rfl
    · have hce' : (i == 0xCE) = false := by simpa using hce
      simp [hce, hce']

theorem vpipeRam_agree (ram : Ram) : Agree Junk (vpipeRam ram) (vpipeApply ram) := by
  intro i hi
  have hscr := scrollRam_jsrVP_agree ram
  have h6d6 : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x6D6 = ram 0x6D6 := by
    rw [scrollRam_6D6]; rfl
  have h74e : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x74E = ram 0x74E := by
    rw [scrollRam_74E]; rfl
  have h6de : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x6DE = scrollApply (ram.set 0xCE (ram 0xCE + 1)) 0x6DE :=
    hscr 0x6DE (by simp [Junk])
  have h774 : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) 0x774 = scrollApply (ram.set 0xCE (ram 0xCE + 1)) 0x774 :=
    hscr 0x774 (by simp [Junk])
  have hiEq : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) i = scrollApply (ram.set 0xCE (ram 0xCE + 1)) i := hscr i hi
  simp only [vpipeRam, vpipeApply, h6d6, h74e, ← chgFlat_eq, chgFlat]
  generalize scrollRam 0xF5 (jsrVP (vpipePreRam ram)) = s1 at h6de h774 hiEq ⊢
  generalize scrollApply (ram.set 0xCE (ram 0xCE + 1)) = s2 at h6de h774 hiEq ⊢
  rw [h6de, h774]
  by_cases hz : s2 0x6DE - 1 = 0
  · simp only [hz, ite_true]
    by_cases c1 : i = 0x722; · subst c1; rfl
    by_cases c2 : i = 0x772; · subst c2; rfl
    by_cases c3 : i = 0x774; · subst c3; rfl
    by_cases c4 : i = 0x752; · subst c4; rfl
    by_cases c5 : i = 0x6DE; · subst c5; rfl
    have b1 : (i == 0x722) = false := by simpa using c1
    have b2 : (i == 0x772) = false := by simpa using c2
    have b3 : (i == 0x774) = false := by simpa using c3
    have b4 : (i == 0x752) = false := by simpa using c4
    have b5 : (i == 0x6DE) = false := by simpa using c5
    simp only [b1, b2, b3, b4, b5, Bool.cond_false]
    exact hiEq
  · simp only [hz, ite_false]
    by_cases c5 : i = 0x6DE; · subst c5; rfl
    have b5 : (i == 0x6DE) = false := by simpa using c5
    simp only [b5, Bool.cond_false]
    exact hiEq

theorem vpipeRam_above (ram : Ram) : Above 0xF9 ram (vpipeRam ram) := by
  intro i h1 h2
  have ha : (i == 0x6DE) = false ∧ (i == 0x752) = false ∧ (i == 0x774) = false ∧
      (i == 0x772) = false ∧ (i == 0x722) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  have htop : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) i = ram i := by
    have hgt : 0x1F7 < i := by revert h1; bv_decide
    have hs := scrollApply_above (ram.set 0xCE (ram 0xCE + 1)) i hgt h2
    have hcongr : scrollRam 0xF5 (jsrVP (vpipePreRam ram)) i =
        scrollRam 0xF5 (jsrS (ram.set 0xCE (ram 0xCE + 1))) i := by
      apply scrollRam_congr
      · intro a hmem
        simp only [scrReads, List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · have hb : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
            (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ (i == 0xCE) = false ∧ i ≠ 0xCE := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
        simp only [jsrVP, vpipePreRam, jsrS, Ram.set, b1, b2, b3, b4, b5, b6, b7, b8, Bool.cond_false, ite_false]
    have hce : i ≠ 0xCE := by revert h1 h2; bv_decide
    rw [hcongr, hs]; simp only [Ram.set, hce, ite_false]
  simp only [vpipeRam, ← chgFlat_eq, chgFlat, a1, a2, a3, a4, a5, Bool.cond_false, ite_self, htop]

def textVpipe : String :=
  "entry B04A F7\nexit AEF6\ntrack 1e0 1ff\ntrack 0 f\ntrack 6d6\ntrack 74e\ntrack 6de\ncell e 3\ncell 1f8 f5\ncell 1f9 ae\n" ++ pLine
def cVpipe : Config.C := Config.parse textVpipe
def tabVpipe : Table := cVpipe.tableWith G0 Smb.prg
def entryVpipe : Box :=
  { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
    cells := [(0x0E, .set [3]), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])] }

def checkVpipe : Bool :=
  checkM Slice.rom cVpipe.exitFn cVpipe.protFn G0 tabVpipe && cVpipe.exit == [0xAEF6] &&
  cVpipe.prot.isEmpty && entryIn G0 tabVpipe entryVpipe && allBoxes tabVpipe segBoxOk

theorem checkVpipe_ok : checkVpipe = true := by native_decide
theorem dom_Vpipe : (List.range 65536).all (fun n => !(!(tabVpipe.at n.toUInt16).isEmpty) || dV [0xB04A, 0xAEF6] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem vpipe_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 3 ∧ c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE))
      (fun a => !(tabVpipe.at a).isEmpty) 0xAEF6
      (fun c c' => At 0xAEF6 0xF9 c' ∧ Agree Junk c'.p.ram (vpipeApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkVpipe_ok
  simp only [checkVpipe, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, ef8, ef9⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryVpipe, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e0, ef8, ef9]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, ef8, ef9⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, -, -, rvp, rsite, rtl, ry, rchg, -⟩ := rom_pipeRout
  obtain ⟨-, rsc, rtab, rgc, rdc, rrts⟩ := rom_sc
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := vpipe_call 0xAEF6 (by intro a h; revert h; bv_decide)
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rvp (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rsite (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rtl (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc ry (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rchg (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rrts (Nat.le_of_ble_eq_true rfl)).1
    (codeAt_rom hc rsc (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rtab (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rgc (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rdc (Nat.le_of_ble_eq_true rfl))
    hI e0 ef8 ef9
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAEF6 j _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (vpipeApply t.p.ram); rw [hp]; exact vpipeRam_agree _
  · show Above 0xF9 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact vpipeRam_above _

theorem chgAreaPipe_respM (y : UInt8) : RespM (chgAreaPipe y) := by
  intro r r' h i hi
  have h6de : r 0x6DE = r' 0x6DE := h 0x6DE mc
  have h722 : (i == 0x722) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => by subst hc; cases hi
  have h774 : (i == 0x774) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun hc => by subst hc; cases hi
  rw [← chgFlat_eq, ← chgFlat_eq]
  simp only [chgFlat, h6de, h722, h774, Bool.cond_false]
  by_cases hz : r' 0x6DE - 1 = 0
  · simp only [hz, ite_true]
    by_cases c1 : i = 0x772; · simp [c1]
    by_cases c2 : i = 0x752; · simp [c2]
    by_cases c3 : i = 0x6DE; · simp [c3]
    have b1 : (i == 0x772) = false := by simpa using c1
    have b2 : (i == 0x752) = false := by simpa using c2
    have b3 : (i == 0x6DE) = false := by simpa using c3
    simp only [b1, b2, b3, Bool.cond_false]
    exact h i hi
  · simp only [hz, ite_false]
    by_cases c3 : i = 0x6DE; · simp [c3]
    have b3 : (i == 0x6DE) = false := by simpa using c3
    simp only [b3, Bool.cond_false]
    exact h i hi

theorem vpipeApply_respM : RespM vpipeApply := by
  intro r r' h i hi
  have h6d6 : r 0x6D6 = r' 0x6D6 := h 0x6D6 mc
  have h74e : r 0x74E = r' 0x74E := h 0x74E mc
  have hce : r 0xCE = r' 0xCE := h 0xCE mc
  have hset : AgreeM (r.set 0xCE (r 0xCE + 1)) (r'.set 0xCE (r' 0xCE + 1)) := by
    rw [hce]; exact ramSet_respM_const h
  have hscr := scrollApply_respM _ _ hset
  simp only [vpipeApply, h6d6, h74e]
  exact chgAreaPipe_respM _ _ _ hscr i hi

set_option maxRecDepth 100000 in
/-- **Universal Routine 3 (`VerticalPipeEntry`, 48 TAS entries)**: exact `verticalPipeEntry F r`
when `F.scroll = scrollApply`. -/
theorem done_vpipe {Inv : Ram → Prop} (hK : FnKeeps Inv vpipeApply) (r : Ram) (h0E : r 0x0E = 3) :
    StSeg Inv r 0xB04A 0xF7 (vpipeApply r) 0xAEF6 0xF9 :=
  fn_stage (C := fun x => x 0x0E = 3 ∧ x 0x1F8 = 0xF5 ∧ x 0x1F9 = 0xAE)
    vpipe_seg (dom_of_all dom_Vpipe) vpipeApply_respM hK
    fun x ha hfr => ⟨(ha 0x0E mc).trans h0E, hfr (0x1F8, 0xF5) (by decide), hfr (0x1F9, 0xAE) (by decide)⟩

theorem done_rout3 {Inv : Ram → Prop} {F : Fns} (hs : F.scroll = scrollApply)
    (hK : FnKeeps Inv vpipeApply) (r : Ram) (h0E : r 0x0E = 3) :
    RunC (Stage Inv r 0xB04A 0xF7) VR 0xAEF6 (Stage Inv (verticalPipeEntry F r) 0xAEF6 0xF9) := by
  rw [vpipeApply_eq hs]
  exact (Run.toC (done_vpipe hK r h0E)).dom (by decide)

/-! ## Routine 4: `FlagpoleSlide` (`$0E = 4`, `$B04A → $AEF6`) -/

def flagEndApply (r : Ram) : Ram := r.set 0x0E 5

def flagEndRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0xA4 else bif i == 7 then 0xB2 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else flagEndApply r i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem flagEnd_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB2A4 ≤ a && a ≤ 0xB2C1)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hfl : CodeAt prg 0x32A4 flagSlideCode) (hI : (p &&& 4 == 0) = false)
    (h0E : ram 0x0E = 4) (h1B : ram 0x1B ≠ 0x30)
    (hf8 : ram 0x1F8 = 0xF5) (hf9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, flagEndRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, flagSlideCode, UInt16.reduceAdd] at hgr hje hfl
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hfl, hI, h0E, hf8, hf9] until 0xAEF6
  all_goals
    intros
    clear hgr hje hfl
    subst hrun
    subst_vars
    call_finish [flagEndRam, flagEndApply, Ram.set]

theorem flagEndRam_agree (ram : Ram) : Agree Junk (flagEndRam ram) (flagEndApply ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
  simp only [flagEndRam, e1, e2, e3, e4, e5, e6, Bool.cond_false]

theorem flagEndRam_above (ram : Ram) : Above 0xF9 ram (flagEndRam ram) := by
  intro i h1 h2
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ i ≠ 0x0E := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := a
  simp only [flagEndRam, flagEndApply, Ram.set, e1, e2, e3, e4, e5, e6, e7, Bool.cond_false, ite_false]

def textFlagEnd : String :=
  "entry B04A F7\nexit AEF6\ntrack 1e0 1ff\ntrack 0 f\ntrack 1b\nsplitcb 1b 8000 ffff 80\ncell e 4\ncell 1f8 f5\ncell 1f9 ae\ncase 1b=0-2f,31-7f\ncase 1b=80-ff\n" ++ pLine
def cFlagEnd : Config.C := Config.parse textFlagEnd
def tabFlagEnd : Table := cFlagEnd.tableWith G0 Smb.prg
def entriesFlagEnd : List Box :=
  [{ pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [4]), (0x1B, vsNe30Lo), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])] },
   { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
     cells := [(0x0E, .set [4]), (0x1B, vsHi), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])] }]

def checkFlagEnd : Bool :=
  checkM Slice.rom cFlagEnd.exitFn cFlagEnd.protFn G0 tabFlagEnd && cFlagEnd.exit == [0xAEF6] &&
  cFlagEnd.prot.isEmpty && entriesFlagEnd.all (entryIn G0 tabFlagEnd) && allBoxes tabFlagEnd segBoxOk

theorem checkFlagEnd_ok : checkFlagEnd = true := by native_decide
theorem dom_FlagEnd : (List.range 65536).all (fun n => !(!(tabFlagEnd.at n.toUInt16).isEmpty) || dV [0xB04A, 0xAEF6] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem flagEnd_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 4 ∧ c.p.ram 0x1B ≠ 0x30 ∧
        c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE))
      (fun a => !(tabFlagEnd.at a).isEmpty) 0xAEF6
      (fun c c' => At 0xAEF6 0xF9 c' ∧ Agree Junk c'.p.ram (flagEndApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkFlagEnd_ok
  simp only [checkFlagEnd, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_boxes_list h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1b, ef8, ef9⟩
    refine ⟨hat.code, hat.nmiOff, ?_⟩
    by_cases hhi : 0x80 ≤ c.p.ram 0x1B
    · refine ⟨entriesFlagEnd[1], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesFlagEnd, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_hi hhi
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
    · refine ⟨entriesFlagEnd[0], List.getElem_mem (by decide),
        ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
      · intro d hd
        simp only [entriesFlagEnd, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · simp [VS.mem, e0]
        · exact mem_ne30Lo (u8_lt_of_not_le hhi) e1b
        · simp [VS.mem, ef8]
        · simp [VS.mem, ef9]
      · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1b, ef8, ef9⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, -, -, -, -, -, -, -, rfls⟩ := rom_pipeRout
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := flagEnd_call 0xAEF6 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rfls (Nat.le_of_ble_eq_true rfl)) hI e0 e1b ef8 ef9
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAEF6 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (flagEndApply t.p.ram); rw [hp]; exact flagEndRam_agree _
  · show Above 0xF9 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact flagEndRam_above _

def flagSlidePre (r : Ram) : Ram :=
  ((r.set 0xFF (r 0x713)).set 0x713 0).set 0x6FC (if r 0xCE < 0x9E then 4 else 0)

def flagSlideRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0xA4 else bif i == 7 then 0xB2 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else flagSlidePre r i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem flagSlide_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E) ||
      (0xB2A4 ≤ a && a ≤ 0xB2BE) || (0xB0E6 ≤ a && a ≤ 0xB0E8)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hgr : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode)
    (hfl : CodeAt prg 0x32A4 flagSlideCode) (hac : CodeAt prg 0x30E6 autoCtrlCode)
    (hI : (p &&& 4 == 0) = false) (h0E : ram 0x0E = 4) (h1B : ram 0x1B = 0x30) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 35)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB0E9, a', x', y', 0xF7, p'⟩, flagSlideRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, flagSlideCode, autoCtrlCode, UInt16.reduceAdd] at hgr hje hfl hac
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 35)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hgr, hje, hfl, hac, hI, h0E, h1B] until 0xB0E9
  all_goals
    intros
    clear hgr hje hfl hac
    subst hrun
    subst_vars
    call_finish [flagSlideRam, flagSlidePre, Ram.set]

theorem flagSlideRam_agree (ram : Ram) : Agree Junk (flagSlideRam ram) (flagSlidePre ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
  simp only [flagSlideRam, e1, e2, e3, e4, e5, e6, Bool.cond_false]

theorem flagSlideRam_above (ram : Ram) : Above 0xF7 ram (flagSlideRam ram) := by
  intro i h1 h2
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F6) = false ∧ (i == 0x1F7) = false ∧ i ≠ 0xFF ∧
      i ≠ 0x713 ∧ i ≠ 0x6FC := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := a
  simp only [flagSlideRam, flagSlidePre, Ram.set,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, Bool.cond_false, ite_false]

def textFlagSlide : String :=
  "entry B04A F7\nexit B0E9\ntrack 1e0 1ff\ntrack 0 f\ntrack 1b\ncell e 4\ncell 1b 30\n" ++ pLine
def cFlagSlide : Config.C := Config.parse textFlagSlide
def tabFlagSlide : Table := cFlagSlide.tableWith G0 Smb.prg
def entryFlagSlide : Box :=
  { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI,
    cells := [(0x0E, .set [4]), (0x1B, .set [0x30])] }

def checkFlagSlide : Bool :=
  checkM Slice.rom cFlagSlide.exitFn cFlagSlide.protFn G0 tabFlagSlide && cFlagSlide.exit == [0xB0E9] &&
  cFlagSlide.prot.isEmpty && entryIn G0 tabFlagSlide entryFlagSlide && allBoxes tabFlagSlide segBoxOk

theorem checkFlagSlide_ok : checkFlagSlide = true := by native_decide
theorem dom_FlagSlide : (List.range 65536).all (fun n => !(!(tabFlagSlide.at n.toUInt16).isEmpty) || dV [0xB04A, 0xB0E9] n.toUInt16) = true := by native_decide

set_option maxRecDepth 100000 in
theorem flagSlide_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ (c.p.ram 0x0E = 4 ∧ c.p.ram 0x1B = 0x30))
      (fun a => !(tabFlagSlide.at a).isEmpty) 0xB0E9
      (fun c c' => At 0xB0E9 0xF7 c' ∧ Agree Junk c'.p.ram (flagSlidePre c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkFlagSlide_ok
  simp only [checkFlagSlide, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1b⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryFlagSlide, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, e0, e1b]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1b⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨rgr, rje, -, rac, -, -, -, -, -, rfls⟩ := rom_pipeRout
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := flagSlide_call 0xB0E9 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rgr (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rje (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rfls (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rac (Nat.le_of_ble_eq_true rfl))
    hI e0 e1b
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB0E9 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (flagSlidePre t.p.ram); rw [hp]; exact flagSlideRam_agree _
  · show Above 0xF7 t.p.ram (Plan.Mach.run k t).p.ram; rw [hp]; exact flagSlideRam_above _

theorem flagEndApply_respM : RespM flagEndApply := fun _ _ h => ramSet_respM_const h

theorem flagSlidePre_respM : RespM flagSlidePre := by
  intro r r' h i hi
  have hce : r 0xCE = r' 0xCE := h 0xCE mc
  have hff : i ≠ 0xFF := fun hc => by subst hc; cases hi
  have h713 : i ≠ 0x713 := fun hc => by subst hc; cases hi
  simp only [flagSlidePre, Ram.set, hce, hff, h713, ite_false]
  by_cases c1 : i = 0x6FC
  · simp only [c1, ite_true]
  · simp only [c1, ite_false]; exact h i hi

/-- Model effect of Routine 4 (`FlagpoleSlide`). -/
def flagSlideApply (F : Fns) (r : Ram) : Ram :=
  if r 0x1B = 0x30 then ctrlPart F (flagSlidePre r) else flagEndApply r

set_option maxRecDepth 100000 in
/-- **Universal Routine 4 (`FlagpoleSlide`)**: covers 100% of every RAM with `$0E = 4`,
in `RunC` form over `VR` from `$B04A` to `$AEF6`. -/
theorem done_rout4 {Inv E₀ E₁ E₂ : Ram → Prop} {F : Fns} (H : Hyps Inv E₀ E₁ E₂ F)
    (hKs : FnKeeps Inv flagSlidePre) (hKe : FnKeeps Inv flagEndApply)
    (r : Ram) (h0E : r 0x0E = 4) :
    RunC (Stage Inv r 0xB04A 0xF7) VR 0xAEF6 (Stage Inv (flagSlideApply F r) 0xAEF6 0xF9) := by
  unfold flagSlideApply
  by_cases h1b : r 0x1B = 0x30
  · simp only [h1b, ite_true]
    have hpre : StSeg Inv r 0xB04A 0xF7 (flagSlidePre r) 0xB0E9 0xF7 :=
      fn_stage (C := fun x => x 0x0E = 4 ∧ x 0x1B = 0x30)
        flagSlide_seg (dom_of_all dom_FlagSlide) flagSlidePre_respM hKs
        fun x ha _ => ⟨(ha 0x0E mc).trans h0E, (ha 0x1B mc).trans h1b⟩
    exact ((Run.toC hpre).then (ctrl_run H (flagSlidePre r))).dom (by decide)
  · simp only [h1b, ite_false]
    have hend : StSeg Inv r 0xB04A 0xF7 (flagEndApply r) 0xAEF6 0xF9 :=
      fn_stage (C := fun x => x 0x0E = 4 ∧ x 0x1B ≠ 0x30 ∧ x 0x1F8 = 0xF5 ∧ x 0x1F9 = 0xAE)
        flagEnd_seg (dom_of_all dom_FlagEnd) flagEndApply_respM hKe
        fun x ha hfr => ⟨(ha 0x0E mc).trans h0E, by rw [ha 0x1B mc]; exact h1b,
          hfr (0x1F8, 0xF5) (by decide), hfr (0x1F9, 0xAE) (by decide)⟩
    exact (Run.toC hend).dom (by decide)

end Smb.Sim

import Smb.Data.ProofRom
import Smb.Sim.RetSegs
import Smb.Sim.RunDone
import Smb.Routine.ScrollHandler
import Smb.Model.Play.Scroll

/-!
# `jsr ScrollHandler` (`$B14C` → `$B14F`, `S = $F7`) as a staged segment

`scrollSeg_call`: the `Plain` call theorem, with `scrollHandler_call` (ported) opaque: RAM
`scrollRam $F5 (jsrS ram)`. `scrollSeg_seg`: on `Mach δ`, safety from the box table `tabSC`
(205 boxes), the post-state through `post_of_call`, the model through `scroll_agree`.
`done_scroll`: the `Hyps.scroll` field for `F.scroll = scrollApply`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

/-- The `jsr` at `$B14C` pushes `$B14E`. -/
def jsrS (ram : Ram) : Ram := fun i => bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB1 else ram i

/-- The cells `scrollRam` reads, besides the one it is asked for. -/
def scrReads : List UInt16 :=
  [0x6FF, 0x3A1, 0x723, 0x755, 0x785, 0x71C, 0x71A, 0x71D, 0x71B, 0x73D, 0x86, 0x6D, 0x0C]

section congr
variable {ram ram' : Ram} (h : ∀ a ∈ scrReads, ram a = ram' a)
include h

private theorem hs : ram 0x6FF = ram' 0x6FF ∧ ram 0x3A1 = ram' 0x3A1 ∧ ram 0x723 = ram' 0x723 ∧
    ram 0x755 = ram' 0x755 ∧ ram 0x785 = ram' 0x785 ∧ ram 0x71C = ram' 0x71C ∧ ram 0x71A = ram' 0x71A ∧
    ram 0x71D = ram' 0x71D ∧ ram 0x71B = ram' 0x71B ∧ ram 0x73D = ram' 0x73D ∧ ram 0x86 = ram' 0x86 ∧
    ram 0x6D = ram' 0x6D ∧ ram 0x0C = ram' 0x0C := by
  simp only [scrReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  exact h

theorem scrMid_congr {i : UInt16} (hi : ram i = ram' i) : scrMid ram i = scrMid ram' i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs h
  have e1 : scrPxs ram = scrPxs ram' := by simp only [scrPxs, h1, h2]
  have e2 : scrolls ram = scrolls ram' := by simp only [scrolls, e1, h3, h4, h5]
  have e3 : scrAmt ram = scrAmt ram' := by simp only [scrAmt, e1, h4]
  have e4 : scrLeftX ram = scrLeftX ram' := by simp only [scrLeftX, e2, e3, h6]
  have e5 : scrLeftPage ram = scrLeftPage ram' := by simp only [scrLeftPage, e2, e3, h6, h7]
  have e6 : scrRightX ram = scrRightX ram' := by simp only [scrRightX, e2, e4, h8]
  have e7 : scrRightPage ram = scrRightPage ram' := by simp only [scrRightPage, e2, e4, e5, h9]
  by_cases e : i = 0x778
  · subst e
    simp only [scrMid, e1, e2, e3, e4, e5, e6, e7, h10, hi]
  · have e' : (i == 0x778) = false := by simpa using e
    simp only [scrMid, e1, e2, e3, e4, e5, e6, e7, h10, hi, e', Bool.and_false, Bool.cond_false]

theorem scrMid_reads : ∀ a ∈ scrReads, scrMid ram a = scrMid ram' a :=
  fun a ha => scrMid_congr h (h a ha)

end congr

theorem objX0 (m : Ram) : objX m 0 = m 0x86 := rfl
theorem objPage0 (m : Ram) : objPage m 0 = m 0x6D := rfl

theorem scrollRam_congr (sp : UInt8) (ram ram' : Ram) (i : UInt16)
    (h : ∀ a ∈ scrReads, ram a = ram' a) (hi : ram i = ram' i) : scrollRam sp ram i = scrollRam sp ram' i := by
  have hm := scrMid_reads h
  obtain ⟨-, -, -, -, -, m6, m7, m8, m9, -, m11, m12, -⟩ := hs hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13⟩ := hs h
  have mi := scrMid_congr h hi
  have g1 : gxoR (scrMid ram) 0 = gxoR (scrMid ram') 0 := by simp only [gxoR, objX0, objPage0, m8, m9, m11, m12]
  have g2 : gxoL (scrMid ram) 0 = gxoL (scrMid ram') 0 := by simp only [gxoL, objX0, objPage0, m6, m7, m11, m12]
  have g3 : scrBits ram = scrBits ram' := by simp only [scrBits, gxoBits, g1, g2]
  have g4 : clampLeft ram = clampLeft ram' := by simp only [clampLeft, g3]
  have g5 : clampRight ram = clampRight ram' := by simp only [clampRight, g3]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -⟩ := hs h
  have e1 : scrPxs ram = scrPxs ram' := by simp only [scrPxs, h1, h2]
  have e2 : scrolls ram = scrolls ram' := by simp only [scrolls, e1, h3, h4, h5]
  have e3 : scrAmt ram = scrAmt ram' := by simp only [scrAmt, e1, h4]
  have e4 : scrLeftX ram = scrLeftX ram' := by simp only [scrLeftX, e2, e3, h6]
  have e5 : scrLeftPage ram = scrLeftPage ram' := by simp only [scrLeftPage, e2, e3, h6, h7]
  have e6 : scrRightX ram = scrRightX ram' := by simp only [scrRightX, e2, e4, h8]
  have e7 : scrRightPage ram = scrRightPage ram' := by simp only [scrRightPage, e2, e4, e5, h9]
  have g6 : clampX ram = clampX ram' := by simp only [clampX, g4, e4, e6]
  have g7 : clampPage ram = clampPage ram' := by simp only [clampPage, g4, e5, e6, e7]
  have g8 : stopsSpeed ram = stopsSpeed ram' := by simp only [stopsSpeed, g4, g5, h13]
  have g9 : gxoCalled (scrMid ram) 0 = gxoCalled (scrMid ram') 0 := by
    simp only [gxoCalled, objX0, objPage0, g1, m6, m7, m8, m9, m11, m12]
  simp only [scrollRam, gxoRam, g1, g3, g4, g5, g6, g7, g8, g9, objX0, m6, m8, m11, mi]

theorem scrollRam_1F6 (r : Ram) : scrollRam 0xF5 r 0x1F6 = r 0x1F6 := by
  sym_exec [scrollRam, gxoRam, scrMid]
theorem scrollRam_1F7 (r : Ram) : scrollRam 0xF5 r 0x1F7 = r 0x1F7 := by
  sym_exec [scrollRam, gxoRam, scrMid]

def scrSiteCode : List UInt8 := smbPrg% 0xB14C 3

section
attribute [local irreducible] scrollRam

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem scrollSeg_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB14C ≤ a && a ≤ 0xB14E || 0xAF93 ≤ a && a ≤ 0xB033 || 0xB038 ≤ a && a ≤ 0xB049 ||
      0xF1F6 ≤ a && a ≤ 0xF22A || 0xF26D ≤ a && a ≤ 0xF281) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hsite : CodeAt prg 0x314C scrSiteCode) (hrts : prg 0x3033 = 0x60) (hcode : CodeAt prg 0x2F93 scrollCode)
    (htab : CodeAt prg 0x71E3 xOffscreenBitsData) (hgcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB14C, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB14F, a', x', y', 0xF7, p'⟩, scrollRam 0xF5 (jsrS ram), prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, scrSiteCode, UInt16.reduceAdd] at hsite
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB14C, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hsite, hrts, hI, scrollRam_1F6, scrollRam_1F7] until 0xB14F calls [scrollHandler_call]
  all_goals
    intros
    clear hsite hcode htab hgcode hdcode
    subst hrun
    subst_vars
    call_finish [jsrS, scrollRam_1F6, scrollRam_1F7]

end

theorem scroll_agree (ram : Ram) : Agree Junk (scrollRam 0xF5 (jsrS ram)) (scrollApply ram) := by
  intro i hi
  have hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9))) = false := by
    simp only [Junk] at hi; revert hi; bv_decide
  simp only [scrollApply, hj, Bool.cond_false]
  apply scrollRam_congr
  · intro a ha
    simp only [scrReads, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have : (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
      simp only [Junk] at hi
      constructor <;> (revert hi; bv_decide)
    simp only [jsrS, this.1, this.2, Bool.cond_false]

theorem scrollApply_above (ram : Ram) (i : UInt16) (h1 : 0x1F7 < i) (h2 : i < 0x200) :
    scrollRam 0xF5 (jsrS ram) i = ram i := by
  have b : (i == 0x3A1) = false ∧ (i == 0) = false ∧ (i == 0x86) = false ∧ (i == 0x6D) = false ∧
      (i == 0x57) = false ∧ (i == 0x1F5) = false ∧ (i == 0x1F4) = false ∧ (i == 4) = false ∧ (i == 7) = false ∧
      (i == 5) = false ∧ (i == 6) = false ∧ (i == 0x1F3) = false ∧ (i == 0x1F2) = false ∧ (i == 0x6FF) = false ∧
      (i == 0x775) = false ∧ (i == 0x73D) = false ∧ (i == 0x71C) = false ∧ (i == 0x73F) = false ∧
      (i == 0x71A) = false ∧ (i == 0x778) = false ∧ (i == 0x71D) = false ∧ (i == 0x71B) = false ∧
      (i == 0x795) = false ∧ (i == 0x1F6) = false ∧ (i == 0x1F7) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (revert h1 h2; bv_decide)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23, b24, b25⟩ := b
  sym_exec [scrollRam, gxoRam, scrMid, jsrS, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]

def textSC : String := "entry B14C F7\nexit B14F\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cSC : Config.C := Config.parse textSC
def tabSC : Table := cSC.tableWith G0 Smb.prg

def checkSC : Bool :=
  checkM Slice.rom cSC.exitFn cSC.protFn G0 tabSC && cSC.exit == [0xB14F] && cSC.prot.isEmpty &&
  entryIn G0 tabSC (topBox 0xB14C 0xF7) && allBoxes tabSC segBoxOk

theorem checkSC_ok : checkSC = true := by native_decide

theorem rom_sc : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x314C scrSiteCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2F93 scrollCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71E3 xOffscreenBitsData = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71F3 getXOffscreenBitsCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x726D dividePDiffCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3033 [0x60] = true := by native_decide

theorem codeAt_rom {s : Plain} (hc : Code Slice.rom s) {o : UInt16} {l : List UInt8}
    (hm : codeMatches (fun a => Slice.rom (a + 0x8000)) o l = true) (hl : o.toNat + l.length ≤ 0x8000) :
    CodeAt s.prg o l := by
  have h := codeAt_of_matches _ _ _ hm
  clear hm
  induction l generalizing o with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_cons] at hl
    refine ⟨?_, ih ?_ h2⟩
    · rw [← h1]
      exact code_prg hc o (by rw [UInt16.lt_iff_toNat_lt]; simp only [UInt16.reduceToNat]; omega)
    · have : (o + 1).toNat = o.toNat + 1 := by
        simp only [UInt16.toNat_add, UInt16.reduceToNat]; omega
      omega

set_option maxRecDepth 100000 in
theorem scrollSeg_seg :
    SegOk (fun c => At 0xB14C 0xF7 c ∧ True) (fun a => !(tabSC.at a).isEmpty) 0xB14F
      (fun c c' => At 0xB14F 0xF7 c' ∧ Agree Junk c'.p.ram (scrollApply c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkSC_ok
  simp only [checkSC, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rom_sc
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := scrollSeg_call 0xB14F (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc r1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r6 (Nat.le_of_ble_eq_true rfl)).1 (codeAt_rom hc r2 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r3 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc r4 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r5 (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB14F (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (scrollApply t.p.ram); rw [hp]; exact scroll_agree _
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    exact scrollApply_above _ i (by simpa using h1) h2

theorem dom_SC : (List.range 65536).all (fun n => !(!(tabSC.at n.toUInt16).isEmpty) || dV [0xB14C, 0xB14F] n.toUInt16) = true := by
  native_decide

/-! ## `Hyps.scroll` -/

theorem scrollApply_respM : RespM scrollApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9))) = false := by
    cases hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9)))
    · rfl
    · exfalso
      have : Junk i := by revert hj; simp only [Junk]; bv_decide
      have := junk_not_M this; rw [this] at hi; cases hi
  simp only [scrollApply, hj, Bool.cond_false]
  apply scrollRam_congr _ _ _ _ _ (e i hi)
  intro a ha
  simp only [scrReads, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact e _ (by decide)

theorem nb {i a : UInt16} (hm : Mcell i = false) (ha : Mcell a = true := by decide) : (i == a) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc hm ha

set_option maxRecDepth 20000 in
theorem scrollApply_frame (r : Ram) (i : UInt16) (hm : Mcell i = false) (h778 : i ≠ 0x778) :
    scrollApply r i = r i := by
  unfold scrollApply
  cases hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9)))
  · simp only [Bool.cond_false]
    have hs : (i == 0) = false ∧ (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
        (i == 0x1F2) = false ∧ (i == 0x1F3) = false ∧ (i == 0x1F4) = false ∧ (i == 0x1F5) = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hj; bv_decide)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hs
    have e778 : (i == 0x778) = false := by simpa using h778
    sym_exec [scrollRam, gxoRam, scrMid, s1, s2, s3, s4, s5, s6, s7, s8, s9, e778,
      nb (a := 0x3A1) hm, nb (a := 0x86) hm, nb (a := 0x6D) hm, nb (a := 0x57) hm, nb (a := 0x6FF) hm,
      nb (a := 0x775) hm, nb (a := 0x73D) hm, nb (a := 0x71C) hm, nb (a := 0x73F) hm, nb (a := 0x71A) hm,
      nb (a := 0x71D) hm, nb (a := 0x71B) hm, nb (a := 0x795) hm]
  · simp only [Bool.cond_true]

/-- `ScrollHandler` changes only bit 0 of `$778` (the nametable bit). -/
theorem scrollApply_778 (r : Ram) : scrollApply r 0x778 &&& 0xFE = r 0x778 &&& 0xFE := by
  have : scrollApply r 0x778 = scrMid r 0x778 := by
    sym_exec [scrollApply, scrollRam, gxoRam]
  rw [this]
  simp only [scrMid]
  cases scrolls r <;> sym_exec [] <;> bv_decide

theorem scrollApply_writesM : WritesM scrollApply :=
  ⟨fun r i hm _ h => scrollApply_frame r i hm h, scrollApply_778⟩

theorem done_scroll {Inv : Ram → Prop} (hK : FnKeeps Inv scrollApply) :
    ∀ r, StSeg Inv r 0xB14C 0xF7 (scrollApply r) 0xB14F 0xF7 :=
  fun _ => fn_stage (C := fun _ => True) scrollSeg_seg (dom_of_all dom_SC) scrollApply_respM hK (fun _ _ _ => trivial)

end Smb.Sim

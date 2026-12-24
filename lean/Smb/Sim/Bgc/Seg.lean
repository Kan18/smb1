import Smb.Sim.Bgc.Tables
import Smb.Sim.Bgc.Checks
import Smb.Sim.DetourC
import Smb.Sim.Leaf.HeadColl

/-!
# `PlayerBGCollision` as a clean staged segment, given its post-state

`bgc_stage`: `$B15A` (S = `$F7`) to `$B15D` (S = `$F7`) as a `StSegC` (clean runs), for every device, from

* T1 (`checkT1_ok`) up to `$B15D` or the head hit `$BCED`;
* `headCollSafe_proved` from `$BCED` to `$DCE7`; its entry condition `HP` comes from T1's exit boxes
  (`hcExit`), except `$300 ≤ $34`, which is the no-overflow assumption at that state (`cleanRam`);
* T2 (`checkT2_ok`) from `$DCE7` to `$B15D`;

composed by `runC_detour`. Two hypotheses remain:

* `BgcInv`: the run invariant gives `$3EE ≤ 1`, `$753 ≤ 1`, `$398 = 0` (T1's entry cells, kept to `$BCED`);
* `BgcPost Inv r r'`: the post-state at the first visit to `$B15D`, given only that the run got there (not `bad`,
  code in ROM, NMIs off). This is the form a `Plain` call theorem of `PlayerBGCollision` discharges through
  `post_of_call`; the safety half (every device, every path, the head hit included) is proved here.
-/
namespace Smb.Sim.Bgc
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Hardware Smb.Model.Play

theorem bndLit_eq : bndLit = bndList := rfl

theorem dV_of_ok {a : UInt16} (h : okPC a = true) : dV [0xB15A, 0xB15D] a = true := by
  have e : dV [0xB15A, 0xB15D] a = okPC a := by
    simp only [dV, okPC, Bnd, bndLit_eq, List.contains_cons, List.contains_nil, Bool.or_false]
    cases a == 0xB15A <;> cases a == 0xB15D <;> cases (0xB15A == a) <;> cases (0xB15D == a) <;> simp_all
  rw [e]; exact h

theorem ok_of_dom {T : Table} (h : domOk T = true) {a : UInt16} (ha : (!(T.at a).isEmpty) = true) :
    okPC a = true := by
  have e := List.all_eq_true.mp h a.toNat (List.mem_range.mpr (UInt16.toNat_lt a))
  have ex : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  rw [ex] at e
  simp only [Bool.or_eq_true] at e
  rcases e with e | e
  · rw [e] at ha; cases ha
  · exact e

theorem memOf {l : List (UInt16 × VS)} {c : UInt16 × VS} {m : UInt16 → UInt8}
    (h : ∀ d ∈ l, d.2.mem (m d.1) = true) (hc : c ∈ l := by simp [hcExit, invCells]) : c.2.mem (m c.1) = true :=
  h c hc

/-- The invariant cells, as `T1`'s entry asks for them. -/
def BgcInv (x : Ram) : Prop := ∀ c ∈ invCells, c.2.mem (x c.1) = true

/-! ## The pieces -/

theorem decT1 : checkM Smb.Slice.rom cfgT1.exitFn cfgT1.protFn G0 T1 = true ∧ cfgT1.exit = [0xBCED, 0xB15D] ∧
    ceBands.all (fun bc => [0, 1].all fun z => crBands.all fun bk => entryIn G0 T1 (eT1 bc z bk)) = true ∧
    allBoxes T1 segBoxOk = true ∧ domOk T1 = true ∧ (T1.at 0xBCED).all exitHC = true ∧
    (T1.at 0xB15D).all (fun b => b.s == 0xF7) = true := by
  have h := checkT1_ok
  simp only [checkT1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨a, b, c, d, e, f, g⟩

theorem decT2 : checkM Smb.Slice.rom cfgT2.exitFn cfgT2.protFn G0 T2 = true ∧ cfgT2.exit = [0xB15D] ∧
    entryIn G0 T2 eT2 = true ∧ allBoxes T2 segBoxOk = true ∧ domOk T2 = true ∧
    (T2.at 0xB15D).all (fun b => b.s == 0xF7) = true := by
  have h := checkT2_ok
  simp only [checkT2, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem box_holds {pc : UInt16} {s : UInt8} {cs : List (UInt16 × VS)} {prot : UInt16 → Bool} {c : Plan.Core}
    (h : At pc s c) (hc : ∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true) :
    Holds prot G0 c.p.ram { pc, s, a := .top, x := .top, y := .top, p := PI, cells := cs } c.p where
  pc := h.pc
  sp := h.sp
  a := rfl
  x := rfl
  y := rfl
  p := pi_mem _ h.i
  i := h.i
  bad := h.bad
  cells := hc
  glob := fun _ => rfl
  frame := fun _ _ => rfl

def Pre1 (c : Plan.Core) : Prop := At 0xB15A 0xF7 c ∧ BgcInv c.p.ram

theorem band_of (v : UInt8) : (∃ bc ∈ ceBands, bc.mem v = true) ∧ ∃ bk ∈ crBands, bk.mem v = true := by
  have e := List.all_eq_true.mp bandsCover_ok v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at e
  simp only [Bool.and_eq_true, List.any_eq_true] at e
  exact e

theorem cellsT1_ok {m : UInt16 → UInt8} (h : BgcInv m) {bc bk : VS} (hc : bc.mem (m 0xCE) = true)
    (hk : bk.mem (m 0x714) = true) : ∀ d ∈ cellsT1 bc (m 0x754) bk, d.2.mem (m d.1) = true := by
  intro d hd
  simp only [cellsT1, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc
  · exact h _ (by simp [invCells])
  · exact h _ (by simp [invCells])
  · exact hk
  · exact h _ (by simp [invCells])
  · simp [VS.mem]

theorem seg1 : SegE Pre1 (fun a => !(T1.at a).isEmpty) cfgT1.exitFn (TabAt T1 cfgT1.protFn) := by
  intro δ _ t hp
  have hz : t.core.p.ram 0x754 = 0 ∨ t.core.p.ram 0x754 = 1 := by
    have := hp.2 (0x754, .set [0, 1]) (by simp [invCells])
    simpa [VS.mem] using this
  obtain ⟨bc, hbc, hc⟩ := (band_of (t.core.p.ram 0xCE)).1
  obtain ⟨bk, hbk, hk⟩ := (band_of (t.core.p.ram 0x714)).2
  have hent : entryIn G0 T1 (eT1 bc (t.core.p.ram 0x754) bk) = true := by
    have h1 := List.all_eq_true.mp decT1.2.2.1 bc hbc
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    rcases hz with e | e <;> rw [e]
    · exact List.all_eq_true.mp h1.1 bk hbk
    · exact List.all_eq_true.mp h1.2 bk hbk
  exact seg_of_boxes (e := eT1 bc (t.core.p.ram 0x754) bk) (Pre := fun c => c = t.core ∧ Pre1 c) decT1.1
    hent decT1.2.2.2.1 (fun _ h => by
      obtain ⟨rfl, h1, h2⟩ := h
      exact ⟨h1.code, h1.nmiOff, box_holds h1 (cellsT1_ok h2 hc hk)⟩) δ t ⟨rfl, hp⟩

theorem exitT1 (a : UInt16) : cfgT1.exitFn a = [0xBCED, 0xB15D].contains a := by
  rw [Config.C.exitFn, decT1.2.1]

/-- At `$BCED`, T1's boxes give `At $BCED $F3` and `hcExit`. -/
theorem at_bced {c c' : Plan.Core} (h : TabAt T1 cfgT1.protFn c c') (hpc : c'.p.regs.pc = 0xBCED) :
    At 0xBCED 0xF3 c' ∧ ∀ d ∈ hcExit, d.2.mem (c'.p.ram d.1) = true := by
  obtain ⟨hcode, hctrl, b, hb, hh⟩ := h
  rw [hpc] at hb
  have he := List.all_eq_true.mp decT1.2.2.2.2.2.1 b hb
  simp only [exitHC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
  refine ⟨⟨hpc, hcode, hh.bad, hh.i, hctrl, hh.sp.trans he.1⟩, fun d hd => ?_⟩
  have hlt : d.1 < 0x800 := by
    simp only [hcExit, invCells, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact cell_mem hcode hh hlt (he.2 d hd)

theorem endOk_of_tab {T : Table} {prot : UInt16 → Bool} {c c' : Plan.Core} (h : TabAt T prot c c') : EndOk c' := by
  obtain ⟨hcode, hctrl, b, hb, hh⟩ := h
  exact ⟨hh.bad, hcode, hctrl⟩

theorem u8_le1 {v : UInt8} (h : (VS.set [0, 1]).mem v = true) : v ≤ 1 :=
  u8_all (fun v => !(VS.set [0, 1]).mem v || decide (v ≤ 1)) (by native_decide) v |> fun e => by
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at e; exact e

theorem hp_of {m : UInt16 → UInt8} (h : ∀ d ∈ hcExit, d.2.mem (m d.1) = true) (h300 : m 0x300 ≤ 0x34) :
    HP m := by
  have e6 := u8_all (fun v => !(VS.set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B,
    0x0C, 0x0D, 0x0E, 0x0F, 0xD0, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9, 0xDA, 0xDB, 0xDC, 0xDD,
    0xDE, 0xDF]).mem v || decide (v ≤ 0x0F ∨ (0xD0 ≤ v ∧ v ≤ 0xDF))) (by native_decide) (m 0x06)
  have e2 := u8_all (fun v => !(VS.set [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0,
    0xC0]).mem v || decide (v &&& 0x0F = 0 ∧ v ≤ 0xC0)) (by native_decide) (m 0x02)
  have c6 := memOf (c := (0x006, .set [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B,
    0x0C, 0x0D, 0x0E, 0x0F, 0xD0, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD7, 0xD8, 0xD9, 0xDA, 0xDB, 0xDC, 0xDD,
    0xDE, 0xDF])) h
  have c2 := memOf (c := (0x002, .set [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0,
    0xC0])) h
  have c7 := memOf (c := (0x007, .set [0x05])) h
  have c3 := memOf (c := (0x3EE, .set [0, 1])) h
  have c5 := memOf (c := (0x753, .set [0, 1])) h
  have c9 := memOf (c := (0x398, .set [0])) h
  simp only [c6, Bool.not_true, Bool.false_or, decide_eq_true_eq] at e6
  simp only [c2, Bool.not_true, Bool.false_or, decide_eq_true_eq] at e2
  simp only [VS.mem, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at c7 c9
  exact ⟨u8_le1 c3, u8_le1 c5, h300, c9, c7, e6, e2.1, e2.2⟩

theorem pre2_holds {c : Plan.Core} (h : At 0xDCE7 0xF5 c ∧ c.p.ram 0x1F6 = 0x5C ∧ c.p.ram 0x1F7 = 0xB1) :
    Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Holds cfgT2.protFn G0 c.p.ram eT2 c.p := by
  obtain ⟨hat, h6, h7⟩ := h
  refine ⟨hat.code, hat.nmiOff, box_holds hat ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · show (VS.set [0x5C]).mem (c.p.ram 0x1F6) = true; rw [h6]; rfl
  · show (VS.set [0xB1]).mem (c.p.ram 0x1F7) = true; rw [h7]; rfl

theorem seg2 : SegOk (fun c => At 0xDCE7 0xF5 c ∧ c.p.ram 0x1F6 = 0x5C ∧ c.p.ram 0x1F7 = 0xB1)
    (fun a => !(T2.at a).isEmpty) 0xB15D (fun _ z => EndOk z) := by
  have h := seg_of_boxes decT2.1 decT2.2.2.1 decT2.2.2.2.1 (fun _ h => pre2_holds h)
  have ex : ∀ a, cfgT2.exitFn a = [0xB15D].contains a := fun a => by rw [Config.C.exitFn, decT2.2.1]
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := h δ t hp k (fun j hj => by rw [ex]; simpa using hk j hj)
  exact ⟨b, g, fun hs => endOk_of_tab (q (by rw [ex]; simpa using hs))⟩

theorem hc_dom : (spec_headColl.dom.all okPC && !spec_headColl.dom.contains 0xB15D) = true := by native_decide

/-! ## The segment -/

/-- The post-state of `PlayerBGCollision`, given only that the run reached `$B15D` (see the module doc). -/
def BgcPost (Inv : Ram → Prop) (r r' : Ram) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), Stage Inv r 0xB15A 0xF7 t.core → ∀ k,
    (∀ j, j < k → pcAt t j ≠ 0xB15D) → pcAt t k = 0xB15D → EndOk (Plan.Mach.run k t).core →
    Stage Inv r' 0xB15D 0xF7 (Plan.Mach.run k t).core

/-- **`PlayerBGCollision` for clean runs**, every device, every path: safety proved, post-state assumed. -/
theorem bgc_stage {Inv : Ram → Prop} {r r' : Ram} (hI : ∀ x, Inv x → BgcInv x) (hpost : BgcPost Inv r r') :
    StSegC Inv r 0xB15A 0xF7 r' 0xB15D 0xF7 := by
  have hc := hc_dom
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  have h₁ : SegE (Stage Inv r 0xB15A 0xF7) (fun a => !(T1.at a).isEmpty) cfgT1.exitFn (TabAt T1 cfgT1.protFn) :=
    fun δ _ t hp => seg1 δ t ⟨hp.here, hI _ hp.inv⟩
  refine runC_detour (c := 0xBCED) (d := 0xDCE7) h₁ (fun a ha => ?_) (by rw [exitT1]; rfl) (by rw [exitT1]; rfl)
    (by decide) (fun _ y _ hq _ => endOk_of_tab hq) headCollSafe_proved (fun _ y _ hq hpc hcl => ?_)
    (by simpa [Spec.Dom] using hc.2) seg2 (fun _ _ _ hq => hq) hpost (fun a ha => ?_)
  · rw [exitT1] at ha
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h
    · exact Or.inr h
    · exact Or.inl h
  · obtain ⟨hat, hx⟩ := at_bced hq hpc
    have h300 : y.p.ram 0x300 ≤ 0x34 := by
      simp only [cleanRam, Bool.and_eq_true, decide_eq_true_eq] at hcl; exact hcl.1
    refine ⟨hat, ?_, ?_, ?_, ?_, hp_of hx h300⟩
    · simpa [VS.mem] using memOf (c := (0x1F4, .set [0xE6])) hx
    · simpa [VS.mem] using memOf (c := (0x1F5, .set [0xDC])) hx
    · simpa [VS.mem] using memOf (c := (0x1F6, .set [0x5C])) hx
    · simpa [VS.mem] using memOf (c := (0x1F7, .set [0xB1])) hx
  · simp only [Bool.or_eq_true, beq_iff_eq] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact dV_of_ok (ok_of_dom decT1.2.2.2.2.1 h)
    · subst h; decide
    · exact dV_of_ok (List.all_eq_true.mp hc.1 a (by simpa [Spec.Dom] using h))
    · subst h; decide
    · exact dV_of_ok (ok_of_dom decT2.2.2.2.2.1 h)

end Smb.Sim.Bgc

import Smb.Sim.Flag.GfxSeg
import Smb.Sim.Flag.Plain

/-!
# `FlagpoleRoutine` with the flag, off the score path, as a staged segment (`$AF32` → `$AF35`)

* Phase 1 (`$AF32` → `$B8AC`): safety from the table `TF1` (five entry cases: not sliding, or the slide step),
  values from `flag_plain_ns` through `post_of_call` (`segP1F`).
* Phase 2 (`$B8AC` → `$AF35`): `segF` (safety; cells outside `FgOut` unchanged).
* `segFlag`: the two by `seg_comp`; at `$AF35`, S = `$F9`, RAM = `flagApply` of the entry RAM outside `FgOut`.
* **`flag_stage`**: `StSeg Inv r $AF32 $F9 (flagApply r) $AF35 $F9` for `flagHere r` and not (sliding and done),
  given `FlagKeeps Inv` and `Inv x → $6EA ∈ {$28, $70, $A8}` (`spec_shufInv`). `StSeg`, not `StSegC`: no room
  premise (nothing here writes the upload buffer).
-/
namespace Smb.Sim.Flag
open Smb Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Bgc Smb.Model.Play Smb.Routine
open Smb.Routine.FlagPost Smb.Hardware

/-! ## A table with several entry boxes -/

theorem seg_of_boxes' {T : Table} {exitF prot : UInt16 → Bool} {stop : UInt16} {es : List Box}
    {Pre : Plan.Core → Prop} {Post : Plan.Core → Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true) (hex : ∀ a, a ≠ stop → exitF a = false)
    (hent : es.all (entryIn G0 T) = true) (hall : allBoxes T segBoxOk = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ ∃ e ∈ es, Holds prot G0 c.p.ram e c.p)
    (hpost : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → (Plan.Mach.run k t).p.bad = false → Code Slice.rom (Plan.Mach.run k t).p →
      (Plan.Mach.run k t).ctrl &&& 0x80 = 0 → Post t.core (Plan.Mach.run k t).core) :
    SegOk Pre (fun a => !(T.at a).isEmpty) stop Post := by
  intro δ _ t hp k hk
  obtain ⟨hc, hn, e, he, hh⟩ := hpre t.core hp
  exact seg_of_box (e := e) (Pre := fun c => Pre c ∧ Holds prot G0 c.p.ram e c.p) hchk hex
    (List.all_eq_true.mp hent e he) hall (fun c h => ⟨(hpre c h.1).1, (hpre c h.1).2.1, h.2⟩)
    (fun δ _ t h => hpost δ t h.1) δ t ⟨hp, hh⟩ k hk

/-! ## Range membership -/

theorem rng_mem (a b : Nat) (hb : b < 256) (v : UInt8) (h1 : a ≤ v.toNat) (h2 : v.toNat ≤ b) :
    (rng a b).mem v = true := by
  simp only [rng, VS.mem, List.contains_iff_mem, List.mem_map, List.mem_range]
  refine ⟨v.toNat - a, by omega, ?_⟩
  rw [show a + (v.toNat - a) = v.toNat by omega]; exact UInt8.ofNat_toNat

theorem mem1' {v w : UInt8} (h : v = w) : (VS.set [w]).mem v = true := by simp [VS.mem, h]

/-! ## Phase 1 -/

def P1F (c : Plan.Core) : Prop :=
  At 0xAF32 0xF9 c ∧ flagHere c.p.ram = true ∧ (flagSliding c.p.ram && flagDone c.p.ram) = false

def Q1F (c c' : Plan.Core) : Prop :=
  At 0xB8AC 0xF7 c' ∧ c'.p.regs.x = 5 ∧ c'.p.ram 0x1F8 = 0x34 ∧ c'.p.ram 0x1F9 = 0xAF ∧
    ∀ i, flagOut i = false → c'.p.ram i = flagApply c.p.ram i

theorem decF1 : checkM Smb.Slice.rom cfgF1.exitFn cfgF1.protFn G0 TF1 = true ∧ cfgF1.exit = [0xB8AC] ∧
    eF1s.all (entryIn G0 TF1) = true ∧ allBoxes TF1 segBoxOk = true ∧ domF1 TF1 = true ∧
    (TF1.at 0xAF35).isEmpty = true := by
  have h := checkF1_ok
  simp only [checkF1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, -⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem holdsF1 {c : Plan.Core} (h : P1F c) : ∃ e ∈ eF1s, Holds cfgF1.protFn G0 c.p.ram e c.p := by
  obtain ⟨hat, hfl, hns⟩ := h
  have h1B : c.p.ram 0x1B = 0x30 := by simpa [flagHere] using hfl
  have hb : ∀ cs, (∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true) → Holds cfgF1.protFn G0 c.p.ram (eF1 cs) c.p :=
    fun cs hc => { pc := hat.pc, sp := hat.sp, a := rfl, x := rfl, y := rfl, p := pi_mem _ hat.i, i := hat.i,
                   bad := hat.bad, cells := hc, glob := fun _ => rfl, frame := fun _ _ => rfl }
  have m1B := mem1' h1B
  by_cases he : c.p.ram 0x0E = 4
  · by_cases hd : c.p.ram 0x1D = 3
    · -- the slide step
      have hlt4 : c.p.ram 0xD4 < 0xAA := by
        revert hns; simp only [flagSliding, flagHere, flagDone, h1B, he, hd]; bv_decide
      have hltc : c.p.ram 0xCE < 0xA2 := by
        revert hns; simp only [flagSliding, flagHere, flagDone, h1B, he, hd]; bv_decide
      have h4 := UInt8.lt_iff_toNat_lt.mp hlt4
      have hc := UInt8.lt_iff_toNat_lt.mp hltc
      simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h4 hc
      refine ⟨_, by simp [eF1s], hb [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, .set [3]), (0xCE, rng 0 0xA1),
        (0xD4, rng 0 0xA9)] ?_⟩
      intro d hd'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl | rfl | rfl | rfl
      · exact mem1' he
      · exact m1B
      · exact mem1' hd
      · exact rng_mem 0 0xA1 (by decide) (c.p.ram 0xCE) (Nat.zero_le _) (by omega)
      · exact rng_mem 0 0xA9 (by decide) (c.p.ram 0xD4) (Nat.zero_le _) (by omega)
    · have hv := UInt8.toNat_lt (c.p.ram 0x1D)
      have hne : (c.p.ram 0x1D).toNat ≠ 3 := fun e => hd (UInt8.toNat_inj.mp (by simpa using e))
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · refine ⟨_, by simp [eF1s], hb [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, rng 0 2)] ?_⟩
        intro d hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl | rfl
        · exact mem1' he
        · exact m1B
        · exact rng_mem 0 2 (by decide) (c.p.ram 0x1D) (Nat.zero_le _) (by omega)
      · refine ⟨_, by simp [eF1s], hb [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, rng 4 0xFF)] ?_⟩
        intro d hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl | rfl
        · exact mem1' he
        · exact m1B
        · exact rng_mem 4 0xFF (by decide) (c.p.ram 0x1D) (by omega) (by omega)
  · have hv := UInt8.toNat_lt (c.p.ram 0x0E)
    have hne : (c.p.ram 0x0E).toNat ≠ 4 := fun e => he (UInt8.toNat_inj.mp (by simpa using e))
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · refine ⟨_, by simp [eF1s], hb [(0x0E, rng 0 3), (0x1B, .set [0x30])] ?_⟩
      intro d hd'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl
      · exact rng_mem 0 3 (by decide) (c.p.ram 0x0E) (Nat.zero_le _) (by omega)
      · exact m1B
    · refine ⟨_, by simp [eF1s], hb [(0x0E, rng 5 0xFF), (0x1B, .set [0x30])] ?_⟩
      intro d hd'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl
      · exact rng_mem 5 0xFF (by decide) (c.p.ram 0x0E) (by omega) (by omega)
      · exact m1B

theorem post1F (δ : Type) [Device δ] (t : Plan.Mach δ) (hp : P1F t.core)
    (k : Nat) (hk : ∀ j, j < k → pcAt t j ≠ 0xB8AC) (hkk : pcAt t k = 0xB8AC)
    (hbad : (Plan.Mach.run k t).p.bad = false) (hcode : Code Slice.rom (Plan.Mach.run k t).p)
    (hnmi : (Plan.Mach.run k t).ctrl &&& 0x80 = 0) : Q1F t.core (Plan.Mach.run k t).core := by
  obtain ⟨hat, hfl, hns⟩ := hp
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hat.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨a', y', p', c', R, he, hI', h8, h9, hR⟩ :=
    flag_plain_ns t.p hat.code hat.pc hat.sp hI hfl hns
  have hp' := post_of_call t he rfl hat.bad hk hkk
  have hp'' : (Plan.Mach.run k t).core.p = _ := hp'
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hp'']
  · simpa using hI'
  · exact h8
  · exact h9
  · exact hR

theorem segP1F : SegOk P1F (fun a => !(TF1.at a).isEmpty) 0xB8AC Q1F := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := decF1
  exact seg_of_boxes' h1 (fun a h => by simp [Config.C.exitFn, h2, h]) h3 h4
    (fun c hc => ⟨hc.1.code, hc.1.nmiOff, holdsF1 hc⟩) post1F

/-! ## The composition -/

/-- `flagApply` does not write `$6EA`, the return-address cells or the caller's frame (off the score path). -/
theorem flagApply_ns_keep (r : Ram) (hns : (flagSliding r && flagDone r) = false) (i : UInt16)
    (h1 : i ≠ 0x08) (h2 : i ≠ 0x41C) (h3 : i ≠ 0xD4) (h4 : i ≠ 0x10E) (h5 : i ≠ 0x10D) : flagApply r i = r i := by
  rw [flagApply_ns r hns, cond_app]
  cases flagSliding r <;> simp [flagStep, setR, h1, h2, h3, h4, h5]

def PreFlag (c : Plan.Core) : Prop :=
  P1F c ∧ (c.p.ram 0x6EA = 0x28 ∨ c.p.ram 0x6EA = 0x70 ∨ c.p.ram 0x6EA = 0xA8)

def FlagPostC (c c' : Plan.Core) : Prop :=
  At 0xAF35 0xF9 c' ∧ ∀ i, i < 0x800 → FgOut i = false → c'.p.ram i = flagApply c.p.ram i

theorem flagOut_fg {i : UInt16} (h : FgOut i = false) : flagOut i = false := by
  revert h; simp only [FgOut, flagOut]; bv_decide

theorem segFlag : SegOk PreFlag (fun a => (!(TF1.at a).isEmpty || a == 0xB8AC) || !(TF.at a).isEmpty) 0xAF35
    FlagPostC := by
  have h₁ := seg_pre segP1F (P' := PreFlag) (fun c h => h.1)
  refine seg_mono (seg_comp h₁ segF ?_ (by simp [decF1.2.2.2.2.2]) (by decide)) (fun _ h => h) ?_
  · rintro c c' ⟨⟨-, -, hns⟩, h6⟩ ⟨hat, hx, h8, h9, hR⟩
    refine ⟨hat, hx, ?_, h8, h9, ?_⟩
    · rw [hR 0x08 (by decide)]
      rw [flagApply_ns _ hns, cond_app]
      cases flagSliding c.p.ram <;> simp [flagStep, setR]
    · rw [hR 0x6EA (by decide), flagApply_ns_keep _ hns _ (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact h6
  · rintro c c'' - ⟨c', hq, hat, hfr⟩
    exact ⟨hat, fun i hi ho => by rw [hfr i hi ho, hq.2.2.2.2 i (flagOut_fg ho)]⟩

/-! ## Staged form -/

/-- **The invariant survives the flag routine off the score path**: RAM after = `flagApply` of the RAM before
outside `FgOut` (scratch, stack `$1E0–$1F9`, sprite page, `$3AE`, `$3B9`, `$3D1`). -/
def FlagKeeps (Inv : Ram → Prop) : Prop :=
  ∀ x y, Inv x → flagHere x = true → (flagSliding x && flagDone x) = false →
    (∀ i, i < 0x800 → FgOut i = false → y i = flagApply x i) → Inv y

theorem flagHere_congr {x r : Ram} (h : AgreeM x r) : flagHere x = flagHere r := by
  simp only [flagHere, h 0x1B (by decide)]

theorem flagSD_congr {x r : Ram} (h : AgreeM x r) : (flagSliding x && flagDone x) = (flagSliding r && flagDone r) := by
  simp only [flagSliding, flagHere, flagDone, h 0x1B (by decide), h 0x0E (by decide), h 0x1D (by decide),
    h 0xD4 (by decide), h 0xCE (by decide)]

/-- On the model cells, `flagApply` (off the score path) depends on the model cells only. -/
theorem flagApply_agree {x r : Ram} (h : AgreeM x r) (hns : (flagSliding r && flagDone r) = false) :
    AgreeM (flagApply x) (flagApply r) := by
  intro i hi
  have hns' : (flagSliding x && flagDone x) = false := by rw [flagSD_congr h]; exact hns
  have hs : flagSliding x = flagSliding r := by
    simp only [flagSliding, flagHere, h 0x1B (by decide), h 0x0E (by decide), h 0x1D (by decide)]
  rw [flagApply_ns x hns', flagApply_ns r hns, cond_app, cond_app, hs]
  cases flagSliding r
  · simp only [setR, Bool.cond_false]; split <;> first | rfl | exact h i hi
  · simp only [Bool.cond_true]
    unfold flagStep setR
    have a41 : x 0x41C = r 0x41C := h 0x41C (by decide)
    have aD4 : x 0xD4 = r 0xD4 := h 0xD4 (by decide)
    by_cases e1 : i = 0x41C
    · rw [if_pos e1, if_pos e1, a41]
    by_cases e2 : i = 0xD4
    · rw [if_neg e1, if_neg e1, if_pos e2, if_pos e2, a41, aD4]
    have hm10E : i ≠ 0x10E := by rintro rfl; exact absurd hi (by decide)
    have hm10D : i ≠ 0x10D := by rintro rfl; exact absurd hi (by decide)
    have hm08 : i ≠ 0x08 := by rintro rfl; exact absurd hi (by decide)
    rw [if_neg e1, if_neg e1, if_neg e2, if_neg e2, if_neg hm10E, if_neg hm10E, if_neg hm10D, if_neg hm10D,
      if_neg hm08, if_neg hm08, h i hi]

theorem dV_flag {a : UInt16} (h : ((!(TF1.at a).isEmpty || a == 0xB8AC) || !(TF.at a).isEmpty) = true) :
    dV [0xAF32, 0xAF35] a = true := by
  have e : bndLit = bndList := rfl
  have hd1 := decF1.2.2.2.2.1
  have hd2 := decF.2.2.2.2.1
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  have ok1 : ∀ b, (!(TF1.at b).isEmpty) = true → okF1 b = true := fun b hb => by
    have e' := List.all_eq_true.mp hd1 b.toNat (List.mem_range.mpr (UInt16.toNat_lt _))
    have ex : b.toNat.toUInt16 = b := UInt16.ofNat_toNat
    rw [ex] at e'
    simp only [Bool.not_eq_true', Bool.or_eq_true] at hb e'
    rcases e' with e' | e'
    · rw [e'] at hb; cases hb
    · exact e'
  have fin : ∀ b, okF1 b = true ∨ okF b = true → dV [0xAF32, 0xAF35] b = true := fun b hb => by
    simp only [okF1, okF, e, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    simp only [dV, Bnd, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    rcases hb with (h | h) | (h | h) <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | exact Or.inl h.symm | exact Or.inr (Or.inl h.symm) | exact Or.inr (Or.inr h.symm)
  rcases h with (h | h) | h
  · exact fin a (Or.inl (ok1 a h))
  · subst h; decide
  · exact fin a (Or.inr (okF_of_dom h))

/-- **`FlagpoleRoutine` with the flag, off the score path, staged.** -/
theorem flag_stage {Inv : Ram → Prop} (hK : FlagKeeps Inv)
    (h6 : ∀ x, Inv x → x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8) {r : Ram}
    (hfl : flagHere r = true) (hns : (flagSliding r && flagDone r) = false) :
    StSeg Inv r 0xAF32 0xF9 (flagApply r) 0xAF35 0xF9 := by
  unfold StSeg Run
  refine seg_mono (P := Stage Inv r 0xAF32 0xF9) ?_ (fun a h => dV_flag h) (fun _ _ _ h => h)
  intro δ _ t hp k hk
  have hag : AgreeM t.p.ram r := hp.agree
  have hfx : flagHere t.p.ram = true := by rw [flagHere_congr hag]; exact hfl
  have hnx : (flagSliding t.p.ram && flagDone t.p.ram) = false := by rw [flagSD_congr hag]; exact hns
  obtain ⟨hb, hg, hq⟩ := segFlag δ t ⟨⟨hp.here, hfx, hnx⟩, h6 _ hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hfr⟩ := hq e
  refine ⟨hat, fun i hi => ?_, hK _ _ hp.inv hfx hnx hfr, ?_⟩
  · rw [hfr i (Mcell_lt hi) (mcell_fgout hi)]; exact flagApply_agree hag hns i hi
  · intro e he
    have ef : frameS 0xF9 = [(0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    have he' := he
    rw [ef] at he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl <;>
    · rw [hfr _ (by decide) (by decide)]
      refine (flagApply_ns_keep t.p.ram hnx _ ?_ ?_ ?_ ?_ ?_).trans (hp.frm _ he) <;> decide

#print axioms flag_stage

end Smb.Sim.Flag

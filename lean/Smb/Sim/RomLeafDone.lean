import Smb.Sim.RomLeaves
import Smb.Sim.SpikeInv
import Smb.Sim.RunPlay
import Smb.Exec.Play.Step

/-!
# The leaf-form segments as discharged fields, with their facts for `InvS`

The specs of `RomLeaves` (`GetPlayerOffscreenBits` twice, the handler shell `sh1`-`sh3`, the sprite-0 part of
the handler `spr1`, and its tail `sprT0`/`sprT1`, which ends at `S = $FB`) lifted by `stage_of_spec(2)`. None writes a model cell, so the model function is the
identity. The RAM-only facts for the spike invariant are proved here too:

* `offs1`, `offs2`: no entry condition; they write none of `InvS`'s cells.
* `spr1` (with the sprite shuffler, L6): entry `$6E4` = 4, kept (its post); no other cell of `InvS` written.
* `sh1` (`$8082`→`$80AB`) keeps `InvS ∧ E₀`: it writes `$778`/`$779` only, and its post gives `$778 < $80`.
* `sh2a`/`sh2b` (`$80AE`→`$80C3`, selector `$773` = 0 / 6) take `InvS ∧ E₀` to `InvS ∧ E₁`: the post sets the
  pointer `$00/$01` to buffer 1 / 2 (`$0301` / `$0341`); the buffers are outside the footprint (`Committed` kept).
* `sh3a`/`sh3b` (`$80C6`→`$80E4`, the clear of buffer 1 / 2) keep `InvS ∧ E₂`, by
  `committed_clear1`/`committed_clear2`.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play Smb.Abs

/-! ## Generic -/

theorem VS.sub_mem' {a b : VS} {v : UInt8} (h : a.sub b = true) (hv : a.mem v = true) : b.mem v = true := by
  cases b with
  | top => rfl
  | set m =>
    cases a with
    | top => simp [VS.sub] at h
    | set l =>
      simp only [VS.sub, List.all_eq_true] at h
      exact h v (by simpa [VS.mem] using hv)

/-- Each constraint of `cs'` follows from one of `cs` on the same cell. -/
def implB (cs cs' : List (UInt16 × VS)) : Bool :=
  cs'.all fun c' => cs.any fun c => c.1 == c'.1 && c.2.sub c'.2

/-- `L`'s postcondition implies `L'`'s entry condition, cell by cell. -/
def QimpP (L L' : Spec) : Bool :=
  L.qalts.all fun cs => L'.alts.any fun cs' => implB (L.pre ++ cs) (L'.pre ++ cs')

theorem P_of_Q' {L L' : Spec} (h : QimpP L L' = true) {x y : Ram} (hq : L.Q x y) : L'.P y := by
  obtain ⟨cs, hcs, hall⟩ := hq
  obtain ⟨cs', hcs', hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp h cs hcs)
  refine ⟨cs', hcs', fun c' hc' => ?_⟩
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hi c' hc')
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  rw [← hb.1]; exact VS.sub_mem' hb.2 (hall c hc)

theorem pre_of_empty {I : Ram → Prop} {L : Spec} (h1 : L.pre = []) (h2 : L.cases = []) : LeafPre I L :=
  fun _ _ => ⟨[], by simp [Spec.alts, h2], by simp [h1]⟩

/-- A leaf that writes none of `InvS`'s cells keeps `InvS`. -/
theorem invS_keeps_disj (L : Spec) (hd : (invSpecs.all fun L' => disjB L L') = true) : LeafKeeps InvS L := by
  intro x y hx hq hfr
  exact invS_keeps_of (I := fun _ => True) _ hd x y ⟨hx, trivial⟩ hq hfr

theorem lt_of_memB {s : VS} {b : Nat} (h : ((List.range 256).all fun n => !s.mem n.toUInt8 || decide (n < b)) = true)
    {v : UInt8} (hv : s.mem v = true) : v.toNat < b := by
  have e := List.all_eq_true.mp h v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex, hv] at e
  simpa using e

theorem mem_of_ltB {s : VS} {b : Nat} (h : ((List.range 256).all fun n => !decide (n < b) || s.mem n.toUInt8) = true)
    {v : UInt8} (hv : v.toNat < b) : s.mem v = true := by
  have e := List.all_eq_true.mp h v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at e
  simpa [hv] using e

/-! ## The checks -/

theorem facts_offs1 : spec_offs1.mcellOk = true ∧ spec_offs1.frameOut = true ∧ spec_offs1.domOut = true ∧
    spec_offs1.regsTop = true := by native_decide
theorem facts_offs2 : spec_offs2.mcellOk = true ∧ spec_offs2.frameOut = true ∧ spec_offs2.domOut = true ∧
    spec_offs2.regsTop = true := by native_decide
theorem facts_sh1 : spec_sh1.mcellOk = true ∧ spec_sh1.frameOut = true ∧ spec_sh1.domOut = true ∧
    spec_sh1.regsTop = true := by native_decide
theorem facts_sh2a : spec_sh2a.mcellOk = true ∧ spec_sh2a.frameOut = true ∧ spec_sh2a.domOut = true ∧
    spec_sh2a.regsTop = true := by native_decide
theorem facts_sh2b : spec_sh2b.mcellOk = true ∧ spec_sh2b.frameOut = true ∧ spec_sh2b.domOut = true ∧
    spec_sh2b.regsTop = true := by native_decide
theorem facts_sh3a : spec_sh3a.mcellOk = true ∧ spec_sh3a.frameOut = true ∧ spec_sh3a.domOut = true ∧
    spec_sh3a.regsTop = true := by native_decide
theorem facts_sh3b : spec_sh3b.mcellOk = true ∧ spec_sh3b.frameOut = true ∧ spec_sh3b.domOut = true ∧
    spec_sh3b.regsTop = true := by native_decide
theorem facts_spr1 : spec_spr1.mcellOk = true ∧ spec_spr1.frameOut = true ∧ spec_spr1.domOut = true ∧
    spec_spr1.regsTop = true := by native_decide

/-- None of `offs1`, `offs2` writes a cell of `InvS`; `spr1` writes none but `spec_gfxInv`'s (`$6E4`); `sh1` none but
`spec_ctlInv`'s (`$778`, `$779`, index 15). -/
theorem disj_rom : (invSpecs.all fun L' => disjB spec_offs1 L') = true ∧
    (invSpecs.all fun L' => disjB spec_offs2 L') = true ∧ True ∧ True ∧
    ((List.range invSpecs.length).all fun j => j == 13 || j == 16 || disjB spec_spr1 invSpecs[j]!) = true ∧
    ((List.range invSpecs.length).all fun j => j == 15 || disjB spec_sh1 invSpecs[j]!) = true := by
  refine ⟨?_, ?_, trivial, trivial, ?_, ?_⟩ <;> native_decide

/-- The shell's pieces: none writes a cell of `InvS`, `$0778`, or the buffers (`sh3a`/`sh3b`: only the cleared
pair and `$0773`); `sh2a`/`sh2b` leave `$0773` alone. -/
theorem disj_shell : (invSpecs.all fun L' => disjB spec_sh2a L') = true ∧
    (invSpecs.all fun L' => disjB spec_sh2b L') = true ∧ (invSpecs.all fun L' => disjB spec_sh3a L') = true ∧
    (invSpecs.all fun L' => disjB spec_sh3b L') = true ∧
    bufOut spec_sh2a [] = true ∧ bufOut spec_sh2b [] = true ∧ bufOut spec_sh1 [] = true ∧
    bufOut spec_sh3a [0x300, 0x301, 0x773] = true ∧ bufOut spec_sh3b [0x340, 0x341, 0x773] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Discharged segments (any invariant, given its two facts) -/

theorem done_offs {Inv : Ram → Prop} (hP : LeafPre Inv spec_offs1) (hK : LeafKeeps Inv spec_offs1) :
    ∀ r, StSeg Inv r 0xB14F 0xF7 r 0xB152 0xF7 :=
  stage_of_spec spec_offs1 check_offs1 facts_offs1.1 facts_offs1.2.1 facts_offs1.2.2.1 facts_offs1.2.2.2 hP hK

theorem done_offs2 {Inv : Ram → Prop} (hP : LeafPre Inv spec_offs2) (hK : LeafKeeps Inv spec_offs2) :
    ∀ r, StSeg Inv r 0xAF10 0xF9 r 0xAF13 0xF9 :=
  stage_of_spec spec_offs2 check_offs2 facts_offs2.1 facts_offs2.2.1 facts_offs2.2.2.1 facts_offs2.2.2.2 hP hK

theorem done_sh1 {Inv : Ram → Prop} (hP : LeafPre Inv spec_sh1) (hK : LeafKeeps Inv spec_sh1) :
    ∀ r, StSeg Inv r 0x8082 0xFC r 0x80AB 0xFC :=
  stage_of_spec spec_sh1 check_sh1 facts_sh1.1 facts_sh1.2.1 facts_sh1.2.2.1 facts_sh1.2.2.2 hP hK

theorem done_sh2a {I I' : Ram → Prop} (hP : LeafPre I spec_sh2a) (hK : LeafKeeps2 I I' spec_sh2a) :
    ∀ r, StSeg2 I I' r 0x80AE 0xFC r 0x80C3 0xFC :=
  stage_of_spec2 spec_sh2a check_sh2a facts_sh2a.1 facts_sh2a.2.1 facts_sh2a.2.2.1 facts_sh2a.2.2.2 hP hK

theorem done_sh2b {I I' : Ram → Prop} (hP : LeafPre I spec_sh2b) (hK : LeafKeeps2 I I' spec_sh2b) :
    ∀ r, StSeg2 I I' r 0x80AE 0xFC r 0x80C3 0xFC :=
  stage_of_spec2 spec_sh2b check_sh2b facts_sh2b.1 facts_sh2b.2.1 facts_sh2b.2.2.1 facts_sh2b.2.2.2 hP hK

theorem done_sh3a {I I' : Ram → Prop} (hP : LeafPre I spec_sh3a) (hK : LeafKeeps2 I I' spec_sh3a) :
    ∀ r, StSeg2 I I' r 0x80C6 0xFC r 0x80E4 0xFC :=
  stage_of_spec2 spec_sh3a check_sh3a facts_sh3a.1 facts_sh3a.2.1 facts_sh3a.2.2.1 facts_sh3a.2.2.2 hP hK

theorem done_sh3b {I I' : Ram → Prop} (hP : LeafPre I spec_sh3b) (hK : LeafKeeps2 I I' spec_sh3b) :
    ∀ r, StSeg2 I I' r 0x80C6 0xFC r 0x80E4 0xFC :=
  stage_of_spec2 spec_sh3b check_sh3b facts_sh3b.1 facts_sh3b.2.1 facts_sh3b.2.2.1 facts_sh3b.2.2.2 hP hK

theorem done_spr1 {Inv : Ram → Prop} (hP : LeafPre Inv spec_spr1) (hK : LeafKeeps Inv spec_spr1) :
    ∀ r, StSeg Inv r 0x8138 0xFC r 0x8168 0xFC :=
  stage_of_spec spec_spr1 check_spr1 facts_spr1.1 facts_spr1.2.1 facts_spr1.2.2.1 facts_spr1.2.2.2 hP hK

/-! ## The facts for `InvS`, `E₀`, `E₁` -/

theorem pre_offs1 : LeafPre InvS spec_offs1 := pre_of_empty rfl rfl
theorem pre_offs2 : LeafPre InvS spec_offs2 := pre_of_empty rfl rfl
theorem keeps_offs1 : LeafKeeps InvS spec_offs1 := invS_keeps_disj _ disj_rom.1
theorem keeps_offs2 : LeafKeeps InvS spec_offs2 := invS_keeps_disj _ disj_rom.2.1

/-- `sh1`'s entry (and exit) condition is `spec_ctlInv`'s: the same cells and sets. -/
theorem sh1_P_iff (x : Ram) : spec_sh1.P x ↔ spec_ctlInv.P x := by
  simp only [Spec.P, Spec.alts, show spec_sh1.pre = spec_ctlInv.pre from rfl,
    show spec_sh1.cases = spec_ctlInv.cases from rfl]

/-- `E₀` cells other than `$778` are outside `sh1`'s footprint; all three outside `sh2`'s is not needed. -/
theorem disj_E₀_sh1 : (spec_sh1.F 0x773 || stackB spec_sh1.s (spec_sh1.depth + 2) 0x773 ||
    spec_sh1.F 0x301 || stackB spec_sh1.s (spec_sh1.depth + 2) 0x301) = false := by native_decide

theorem lt80_of_ctl {x : Ram} (h : CtlOk x) : x 0x778 < 0x80 := by
  have := h.1; revert this; generalize x 0x778 = v; intro h; bv_decide

theorem pre_sh1 {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ E₀ l1 l2 x) spec_sh1 := fun x hx =>
  (sh1_P_iff x).2 (by have h := hx.1 15 (by decide); rwa [ctl_idx] at h)

theorem keeps_sh1 {l1 l2 : Nat} (b1 : l1 ≤ 0x400) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ E₀ l1 l2 x) (fun x => InvS x ∧ E₀ l1 l2 x) spec_sh1 := by
  intro x y hx hq hfr
  have hy : spec_ctlInv.P y := (sh1_P_iff y).1 (P_of_Q rfl hq)
  have hInv : InvS y := by
    intro j hj
    by_cases e : j = 15
    · subst e; rw [ctl_idx]; exact hy
    · have hd := List.all_eq_true.mp disj_rom.2.2.2.2.2 j (List.mem_range.mpr hj)
      simp only [Bool.or_eq_true, beq_iff_eq, e, false_or, getElem!_pos invSpecs j hj] at hd
      exact keep_of_disj hd hfr (hx.1 j hj)
  refine ⟨hInv, ?_⟩
  have d := disj_E₀_sh1
  simp only [Bool.or_eq_false_iff] at d
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := d
  obtain ⟨e1, e2, -⟩ := hx.2
  refine ⟨committed_of_frame disj_shell.2.2.2.2.2.2.1 b1 b2 e1 hfr, ?_, ?_⟩
  · rw [Sel, hfr _ (by decide) d1 (notStack d2)]; exact e2
  · exact lt80_of_ctl ((ctl_P_iff y).1 hy)

/-- A one-value set: membership is equality. -/
theorem mem_set1 {v w : UInt8} : (Smb.Abs.VS.set [w]).mem v = true ↔ v = w := by
  simp [Smb.Abs.VS.mem]

/-- The value of cell `a` after a leaf, from its `Q`, when `(a, {w})` is in every post alternative. -/
theorem q_val {L : Spec} {x y : Ram} (hq : L.Q x y) {a : UInt16} {w : UInt8}
    (h : ∀ cs ∈ L.qalts, (a, Smb.Abs.VS.set [w]) ∈ L.pre ++ cs) : y a = w := by
  obtain ⟨cs, hcs, hall⟩ := hq
  exact mem_set1.mp (hall _ (h cs hcs))

theorem lt80_and {v : UInt8} (h : v < 0x80) : v &&& 0x80 = 0 := by revert h; bv_decide

/-- `spr1`'s entry (and exit) condition is `spec_shufInv`'s. -/
theorem spr1_P_iff (x : Ram) : spec_spr1.P x ↔ spec_shufInv.P x := by
  simp only [Spec.P, Spec.alts, show spec_spr1.pre = spec_shufInv.pre from rfl,
    show spec_spr1.cases = spec_shufInv.cases from rfl]

theorem shuf_idx : invSpecs[16]'(by decide) = spec_shufInv := rfl

/-- Every row has `$6E4 = 4`. -/
theorem shuf_6E4B : (spec_shufInv.alts.all fun cs => cs.any fun c => c.1 == 0x6E4 &&
    (List.range 256).all fun n => !c.2.mem n.toUInt8 || n == 4) = true := by native_decide

theorem shuf_6E4 {x : Ram} (h : spec_shufInv.P x) : x 0x6E4 = 4 := by
  obtain ⟨cs, hcs, hall⟩ := h
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp shuf_6E4B cs hcs)
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hm := hall c (List.mem_append_right _ hc)
  rw [hb.1] at hm
  have e := List.all_eq_true.mp hb.2 (x 0x6E4).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x 0x6E4).toNat.toUInt8 = x 0x6E4 := UInt8.ofNat_toNat
  rw [ex, hm] at e
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at e
  exact UInt8.toNat_inj.mp (by simpa using e)

theorem pre_spr1 : LeafPre InvS spec_spr1 := fun x hx =>
  (spr1_P_iff x).2 (by have h := hx 16 (by decide); rwa [shuf_idx] at h)

/-- `spr1` keeps `InvS`: the `shuffle` clause by its post (the same row or the next), `$6E4` = 4 from it, `$711`
(not in its footprint) by the frame, the rest by disjointness. -/
theorem keeps_spr1 : LeafKeeps InvS spec_spr1 := by
  intro x y hx hq hfr j hj
  have hy : spec_shufInv.P y := (spr1_P_iff y).1 (P_of_Q rfl hq)
  by_cases e16 : j = 16
  · subst e16; rw [shuf_idx]; exact hy
  by_cases e : j = 13
  · subst e
    obtain ⟨cs, hcs, h⟩ : spec_gfxInv.P x := hx 13 hj
    have e : cs = [] := by simpa [spec_gfxInv, Spec.alts] using hcs
    subst e
    have h711 := h (0x711, .set [0]) (by simp [spec_gfxInv])
    have y711 : y 0x711 = x 0x711 := hfr _ (by decide) (by native_decide) (notStack (by native_decide))
    show spec_gfxInv.P y
    refine ⟨[], by simp [Spec.alts, spec_gfxInv], fun c hc => ?_⟩
    simp only [spec_gfxInv, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact mem_set1.mpr (shuf_6E4 hy)
    · simpa [y711] using h711
  · have hd := List.all_eq_true.mp disj_rom.2.2.2.2.1 j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, e, e16, false_or] at hd
    rw [getElem!_pos invSpecs j hj] at hd
    exact keep_of_disj hd hfr (hx j hj)

theorem pre_sh2a {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ (E₀ l1 l2 x ∧ x 0x773 = 0)) spec_sh2a := by
  intro x hx
  refine ⟨[], by simp [Spec.alts, spec_sh2a], fun c hc => ?_⟩
  simp only [spec_sh2a, List.append_nil, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2.2

theorem pre_sh2b {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ (E₀ l1 l2 x ∧ x 0x773 = 6)) spec_sh2b := by
  intro x hx
  refine ⟨[], by simp [Spec.alts, spec_sh2b], fun c hc => ?_⟩
  simp only [spec_sh2b, List.append_nil, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2.2

theorem keeps_sh2a {l1 l2 : Nat} (b1 : l1 ≤ 0x400) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ (E₀ l1 l2 x ∧ x 0x773 = 0)) (fun x => InvS x ∧ E₁ l1 l2 x) spec_sh2a := by
  intro x y hx hq hfr
  refine ⟨invS_keeps_disj _ disj_shell.1 x y hx.1 hq hfr, committed_of_frame disj_shell.2.2.2.2.1 b1 b2 hx.2.1.1 hfr,
    b1, b2, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [hfr 0x778 (by decide) (by native_decide) (notStack (by native_decide))]; exact lt80_and hx.2.1.2.2
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])

theorem keeps_sh2b {l1 l2 : Nat} (b1 : l1 ≤ 0x400) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ (E₀ l1 l2 x ∧ x 0x773 = 6)) (fun x => InvS x ∧ E₁ l1 l2 x) spec_sh2b := by
  intro x y hx hq hfr
  refine ⟨invS_keeps_disj _ disj_shell.2.1 x y hx.1 hq hfr,
    committed_of_frame disj_shell.2.2.2.2.2.1 b1 b2 hx.2.1.1 hfr, b1, b2, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [hfr 0x778 (by decide) (by native_decide) (notStack (by native_decide))]; exact lt80_and hx.2.1.2.2
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])

theorem pre_sh3a {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ (E₂ l1 l2 x ∧ x 0x773 = 0)) spec_sh3a := by
  intro x hx
  refine ⟨[(0x773, .set [0])], by simp [Spec.alts, spec_sh3a], fun c hc => ?_⟩
  simp only [spec_sh3a, List.nil_append, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2.2

theorem pre_sh3b {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ (E₂ l1 l2 x ∧ x 0x773 = 6)) spec_sh3b := by
  intro x hx
  refine ⟨[(0x773, .set [6])], by simp [Spec.alts, spec_sh3b], fun c hc => ?_⟩
  simp only [spec_sh3b, List.nil_append, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2.2

theorem keeps_sh3a {l1 l2 : Nat} (b1 : l1 ≤ 0x400) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ (E₂ l1 l2 x ∧ x 0x773 = 0)) (fun x => InvS x ∧ E₂ l1 l2 x) spec_sh3a := by
  intro x y hx hq hfr
  refine ⟨invS_keeps_disj _ disj_shell.2.2.1 x y hx.1 hq hfr,
    committed_clear1_of disj_shell.2.2.2.2.2.2.2.1 b1 b2 hx.2.1.1 ?_ ?_ hfr, Or.inl ?_⟩ <;>
    exact q_val hq (by simp [Spec.qalts, spec_sh3a])

theorem keeps_sh3b {l1 l2 : Nat} (b1 : l1 ≤ 0x3E) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ (E₂ l1 l2 x ∧ x 0x773 = 6)) (fun x => InvS x ∧ E₂ l1 l2 x) spec_sh3b := by
  intro x y hx hq hfr
  refine ⟨invS_keeps_disj _ disj_shell.2.2.2.1 x y hx.1 hq hfr,
    committed_clear2_of disj_shell.2.2.2.2.2.2.2.2 b1 b2 hx.2.1.1 ?_ ?_ hfr, Or.inl ?_⟩ <;>
    exact q_val hq (by simp [Spec.qalts, spec_sh3b])

/-! ## The handler's tail (`S` changes) and the sprite part as `Hyps.sprites` / `Hyps.pausedSkip` -/

theorem facts_sprT : spec_sprT0.mcellOk = true ∧ spec_sprT0.frameOut = true ∧ spec_sprT0.domOut = true ∧
    spec_sprT0.regsTop = true ∧ spec_sprT1.mcellOk = true ∧ spec_sprT1.frameOut = true ∧
    spec_sprT1.domOut = true ∧ spec_sprT1.regsTop = true := by native_decide

/-- Not paused: `$8168` → `$8175`. -/
theorem done_sprT0 {I I' : Ram → Prop} (hP : LeafPre I spec_sprT0) (hK : LeafKeeps2 I I' spec_sprT0) :
    ∀ r, StSeg2 I I' r 0x8168 0xFC r 0x8175 0xFB :=
  stage_of_specS spec_sprT0 0xFB check_sprT0 facts_sprT.1 facts_sprT.2.1 facts_sprT.2.2.1 facts_sprT.2.2.2.1
    (by decide) hP hK

/-- Paused: `$8168` → `$8178`. -/
theorem done_sprT1 {I I' : Ram → Prop} (hP : LeafPre I spec_sprT1) (hK : LeafKeeps2 I I' spec_sprT1) :
    ∀ r, StSeg2 I I' r 0x8168 0xFC r 0x8178 0xFB :=
  stage_of_specS spec_sprT1 0xFB check_sprT1 facts_sprT.2.2.2.2.1 facts_sprT.2.2.2.2.2.1 facts_sprT.2.2.2.2.2.2.1
    facts_sprT.2.2.2.2.2.2.2 (by decide) hP hK

/-- A stage whose model RAM has `J` (on model cells only) has `Inv ∧ J`. -/
theorem stage_and {Inv J : Ram → Prop} {r : Ram} {pc : UInt16} {s : UInt8} (hJ : ∀ x, AgreeM x r → J x)
    {c : Plan.Core} (h : Stage Inv r pc s c) : Stage (fun x => Inv x ∧ J x) r pc s c :=
  ⟨h.here, h.agree, ⟨h.inv, hJ _ h.agree⟩, h.frm⟩

theorem paused_congr {x r : Ram} (h : AgreeM x r) : paused x = paused r := by
  simp only [paused, h 0x776 (by decide)]

theorem done_sprites {Inv : Ram → Prop} (hP1 : LeafPre Inv spec_spr1) (hK1 : LeafKeeps Inv spec_spr1)
    (hP : LeafPre (fun x => Inv x ∧ paused x = false) spec_sprT0)
    (hK : LeafKeeps2 (fun x => Inv x ∧ paused x = false) Inv spec_sprT0) :
    ∀ r, paused r = false → StSeg Inv r 0x8138 0xFC r 0x8175 0xFB := fun r hp =>
  run_dom' ((run_post (done_spr1 hP1 hK1 r) fun _ h =>
      stage_and (J := fun x => paused x = false) (fun x ha => (paused_congr ha).trans hp) h).then
    (done_sprT0 hP hK r)) (by decide)

theorem done_pausedSkip {Inv : Ram → Prop} (hP1 : LeafPre Inv spec_spr1) (hK1 : LeafKeeps Inv spec_spr1)
    (hP : LeafPre (fun x => Inv x ∧ paused x = true) spec_sprT1)
    (hK : LeafKeeps2 (fun x => Inv x ∧ paused x = true) Inv spec_sprT1) :
    ∀ r, paused r = true → StSeg Inv r 0x8138 0xFC r 0x8178 0xFB := fun r hp =>
  run_dom' ((run_post (done_spr1 hP1 hK1 r) fun _ h =>
      stage_and (J := fun x => paused x = true) (fun x ha => (paused_congr ha).trans hp) h).then
    (done_sprT1 hP hK r)) (by decide)

/-! ## `GameCoreRoutine`'s test of `OperMode_Task` (`$AEF6`): `engPre` (`$772 ≥ 3`) and `engSkip` (`$772 < 3`) -/

theorem facts_eng : spec_engPre.mcellOk = true ∧ spec_engPre.frameOut = true ∧ spec_engPre.domOut = true ∧
    spec_engPre.regsTop = true ∧ spec_engSkip.mcellOk = true ∧ spec_engSkip.frameOut = true ∧
    spec_engSkip.domOut = true ∧ spec_engSkip.regsTop = true := by native_decide

/-- Strengthening a run's precondition. -/
theorem run_pre {P P' Q : Plan.Core → Prop} {V : List UInt16} {b : UInt16} (h : Run P V b Q)
    (hP : ∀ c, P' c → P c) : Run P' V b Q := by
  intro δ _ t hp
  exact h δ t (hP _ hp)

theorem engPre_cover : (List.range 256).all (fun n => !decide (3 ≤ n) || spec_engPre.alts.any fun cs =>
    (spec_engPre.pre ++ cs).all fun c => c.1 == 0x772 && c.2.mem n.toUInt8) = true := by native_decide

theorem pre_engPre {Inv : Ram → Prop} : LeafPre (fun x => Inv x ∧ 3 ≤ x 0x772) spec_engPre := by
  intro x hx
  have e := List.all_eq_true.mp engPre_cover (x 0x772).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x 0x772).toNat.toUInt8 = x 0x772 := UInt8.ofNat_toNat
  have h3 : 3 ≤ (x 0x772).toNat := UInt8.le_iff_toNat_le.mp hx.2
  rw [ex] at e
  simp only [h3, decide_true, Bool.not_true, Bool.false_or] at e
  obtain ⟨cs, hcs, hall⟩ := List.any_eq_true.mp e
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have := List.all_eq_true.mp hall c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1]; exact this.2

theorem engSkip_lt : ((List.range 256).all fun n => !decide (n < 3) || (VS.set [0, 1, 2]).mem n.toUInt8) = true := by
  native_decide

theorem pre_engSkip {Inv : Ram → Prop} :
    ∀ x, (Inv x ∧ x 0x772 < 3) → FrameOk spec_engSkip.s x → spec_engSkip.P x := by
  intro x hx hf
  have h1 : x 0x1FA = 0x77 := hf (0x1FA, 0x77) (by decide)
  have h2 : x 0x1FB = 0x81 := hf (0x1FB, 0x81) (by decide)
  refine ⟨[(0x1FA, .set [0x77]), (0x1FB, .set [0x81])], by simp [Spec.alts, spec_engSkip], fun c hc => ?_⟩
  simp only [spec_engSkip, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact mem_of_ltB engSkip_lt (UInt8.lt_iff_toNat_lt.mp hx.2)
  · simp only [h1]; decide
  · simp only [h2]; decide

/-- `$772 ≥ 3`: on to the engine (`$AEFE`). -/
theorem done_engPre {Inv : Ram → Prop} (hK : LeafKeeps2 (fun x => Inv x ∧ 3 ≤ x 0x772) Inv spec_engPre) :
    ∀ r, 3 ≤ r 0x772 → StSeg Inv r 0xAEF6 0xF9 r 0xAEFE 0xF9 := fun r h3 =>
  run_pre (stage_of_spec2 spec_engPre check_engPre facts_eng.1 facts_eng.2.1 facts_eng.2.2.1 facts_eng.2.2.2.1
      pre_engPre hK r)
    (fun _ h => stage_and (J := fun x => 3 ≤ x 0x772) (fun x ha => by rw [ha 0x772 (by decide)]; exact h3) h)

/-- `$772 < 3`: `GameCoreRoutine` returns, to the handler's tail at `$8178` (`S = $FB`). -/
theorem done_engSkip {Inv : Ram → Prop} (hK : LeafKeeps2 (fun x => Inv x ∧ x 0x772 < 3) Inv spec_engSkip) :
    ∀ r, r 0x772 < 3 → StSeg Inv r 0xAEF6 0xF9 r 0x8178 0xFB := fun r h3 =>
  run_pre (stage_of_specSF spec_engSkip 0xFB check_engSkip facts_eng.2.2.2.2.1 facts_eng.2.2.2.2.2.1
      facts_eng.2.2.2.2.2.2.1 facts_eng.2.2.2.2.2.2.2 (by decide) pre_engSkip hK r)
    (fun _ h => stage_and (J := fun x => x 0x772 < 3) (fun x ha => by rw [ha 0x772 (by decide)]; exact h3) h)

/-! ## `GameTimer` (`$B74F`, called at `$AF35`) when it does nothing -/

/-- A leaf precondition from one cell: every value `n` with `C n` is in some alternative that names only `a`. -/
theorem P_of_cover (L : Spec) (a : UInt16) (C : Nat → Bool)
    (h : (List.range 256).all (fun n => !C n || L.alts.any fun cs =>
      (L.pre ++ cs).all fun c => c.1 == a && c.2.mem n.toUInt8) = true)
    (x : Ram) (hx : C (x a).toNat = true) : L.P x := by
  have e := List.all_eq_true.mp h (x a).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x a).toNat.toUInt8 = x a := UInt8.ofNat_toNat
  rw [ex, hx] at e
  simp only [Bool.not_true, Bool.false_or] at e
  obtain ⟨cs, hcs, hall⟩ := List.any_eq_true.mp e
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have := List.all_eq_true.mp hall c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1]; exact this.2

theorem gtIdle_covers :
    (List.range 256).all (fun n => !(n == 0) || spec_gtIdle.alts.any fun cs =>
      (spec_gtIdle.pre ++ cs).all fun c => c.1 == 0x770 && c.2.mem n.toUInt8) = true ∧
    (List.range 256).all (fun n => !(decide (n < 8) || n == 0x0B) || spec_gtIdle.alts.any fun cs =>
      (spec_gtIdle.pre ++ cs).all fun c => c.1 == 0x0E && c.2.mem n.toUInt8) = true ∧
    (List.range 256).all (fun n => !decide (2 ≤ n) || spec_gtIdle.alts.any fun cs =>
      (spec_gtIdle.pre ++ cs).all fun c => c.1 == 0xB5 && c.2.mem n.toUInt8) = true ∧
    (List.range 256).all (fun n => !(n != 0) || spec_gtIdle.alts.any fun cs =>
      (spec_gtIdle.pre ++ cs).all fun c => c.1 == 0x787 && c.2.mem n.toUInt8) = true := by native_decide

theorem pre_gtIdle {Inv : Ram → Prop} : LeafPre (fun x => Inv x ∧ gtIdle x) spec_gtIdle := by
  intro x hxx
  have hx := hxx.2
  obtain ⟨c1, c2, c3, c4⟩ := gtIdle_covers
  rcases hx with h | h | h | h | h
  · exact P_of_cover _ _ _ c1 x (by simp [h])
  · exact P_of_cover _ _ _ c2 x (by simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; exact Or.inl (UInt8.lt_iff_toNat_lt.mp h))
  · exact P_of_cover _ _ _ c2 x (by simp [h])
  · exact P_of_cover _ _ _ c3 x (by simpa using UInt8.le_iff_toNat_le.mp h)
  · refine P_of_cover _ _ _ c4 x ?_
    have : (x 0x787).toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
    simpa using this

theorem facts_gtIdle : spec_gtIdle.mcellOk = true ∧ spec_gtIdle.frameOut = true ∧ spec_gtIdle.domOut = true ∧
    spec_gtIdle.regsTop = true := by native_decide

theorem gtIdle_congr {x r : Ram} (h : AgreeM x r) (hr : gtIdle r) : gtIdle x := by
  unfold gtIdle at *
  rw [h 0x770 (by decide), h 0x0E (by decide), h 0xB5 (by decide), h 0x787 (by decide)]
  exact hr

/-- The timer does not tick: nothing changes. -/
theorem done_gtIdle {Inv : Ram → Prop} (hK : LeafKeeps2 (fun x => Inv x ∧ gtIdle x) Inv spec_gtIdle) :
    ∀ r, gtIdle r → StSeg Inv r 0xAF35 0xF9 r 0xAF38 0xF9 := fun r hr =>
  run_pre (stage_of_spec2 spec_gtIdle check_gtIdle facts_gtIdle.1 facts_gtIdle.2.1 facts_gtIdle.2.2.1
      facts_gtIdle.2.2.2 pre_gtIdle hK r)
    (fun _ h => stage_and (J := gtIdle) (fun x ha => gtIdle_congr ha hr) h)

end Smb.Sim

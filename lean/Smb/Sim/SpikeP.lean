import Smb.Sim.RomLeafDone
import Smb.Sim.HoleSeg

/-!
# The spike's run invariant without the buffers (`InvQ`), with the NMI-enable clause

The spike's full run invariant is `InvP x := InvQ x ∧ BufP x` (`Smb.Sim.Spike`, Spike.lean), `BufP` being the VRAM
buffers (`Committed 52 33` and the selector). The `keepsP_*` lemmas here and in the segment files are about `InvQ`.

`InvQ x := InvS x ∧ x $778 < $80`. The handler's tail writes `$778` to PPU register 0 (`$816C`), so NMIs stay
off there only if bit 7 of `$778` is clear. That holds of the real game at every boundary of the play run: the
handler clears it at `$8082` (`sh1`), `ScrollHandler` keeps bit 7 (`scrollApply_778`), and no other piece writes
`$778` except the upload, whose post keeps it below `$80` (`USPost`, `kUS`); each other lifted leaf's footprint avoids
it (`out778`), and each proved model function leaves it alone. It used to
be only in the entry predicate `E₀`; it is a clause of the run invariant now, not a new restriction.

Every fact `Facts InvQ (E₀ l1 l2) (E₁ l1 l2) (E₂ l1 l2) l1 l2` needs is here, mostly by transport from the
`InvS` facts (`fnKeeps_P`, `keeps_P`, `keeps_PE`), plus the new leaves: `sh1`, `sh2a`/`sh2b`, `sh3a`/`sh3b`,
`offs1`/`offs2`, `spr1` and the tail `sprT0`/`sprT1`, and the obligations `pUS`/`kUS` of the UpdateScreen call.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play Smb.Abs

def InvQ (x : Ram) : Prop := InvS x ∧ x 0x778 < 0x80

theorem not_junk778 : ¬ Junk 0x778 := by simp [Junk]

/-! ## Transport from `InvS` -/

theorem fnKeeps_P {f : Ram → Ram} (hK : FnKeeps InvS f) (h : ∀ x, x 0x778 < 0x80 → f x 0x778 < 0x80) :
    FnKeeps InvQ f :=
  fun x y hx hag => ⟨hK x y hx.1 hag, by rw [hag 0x778 not_junk778]; exact h x hx.2⟩

theorem fnKeeps_P' {f : Ram → Ram} (hK : FnKeeps InvS f) (h : ∀ x, f x 0x778 = x 0x778) : FnKeeps InvQ f :=
  fnKeeps_P hK fun x hx => by rw [h]; exact hx

/-- The leaf writes neither `$778` nor its stack area there. -/
def out778 (L : Spec) : Bool := !L.F 0x778 && !stackB L.s (L.depth + 2) 0x778

theorem keep778 {L : Spec} (hd : out778 L = true) {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) : y 0x778 = x 0x778 := by
  simp only [out778, Bool.and_eq_true, Bool.not_eq_true'] at hd
  exact hfr _ (by decide) hd.1 (notStack hd.2)

theorem pre_P {L : Spec} (h : LeafPre InvS L) : LeafPre InvQ L := fun x hx => h x hx.1

theorem keeps_P {L : Spec} (h : LeafKeeps InvS L) (hd : out778 L = true) : LeafKeeps InvQ L :=
  fun x y hx hq hfr => ⟨h x y hx.1 hq hfr, by rw [keep778 hd hfr]; exact hx.2⟩

theorem pre_PE {E : Ram → Prop} {L : Spec} (h : LeafPre (fun x => InvS x ∧ E x) L) :
    LeafPre (fun x => InvQ x ∧ E x) L := fun x hx => h x ⟨hx.1.1, hx.2⟩

theorem keeps_PE {E E' : Ram → Prop} {L : Spec} (h : LeafKeeps2 (fun x => InvS x ∧ E x) (fun x => InvS x ∧ E' x) L)
    (hd : out778 L = true) : LeafKeeps2 (fun x => InvQ x ∧ E x) (fun x => InvQ x ∧ E' x) L :=
  fun x y hx hq hfr =>
    let h' := h x y ⟨hx.1.1, hx.2⟩ hq hfr
    ⟨⟨h'.1, by rw [keep778 hd hfr]; exact hx.1.2⟩, h'.2⟩

/-! ## The proved functional segments -/

theorem keep778_scroll (x : Ram) (h : x 0x778 < 0x80) : scrollApply x 0x778 < 0x80 := by
  have e := scrollApply_778 x
  revert e h
  generalize scrollApply x 0x778 = a
  generalize x 0x778 = b
  intro h e; revert h e; bv_decide

theorem keepsP_ground : FnKeeps InvQ onGroundApply :=
  fnKeeps_P' keeps_ground fun x => onGroundApply_keep x _ (by decide)
theorem keepsP_scroll : FnKeeps InvQ scrollApply := fnKeeps_P keeps_scroll keep778_scroll
theorem keepsP_set789 : FnKeeps InvQ (fun r => r.set 0x789 0x18) :=
  fnKeeps_P' keeps_set789 fun x => by simp [Ram.set]
theorem keepsP_id : FnKeeps InvQ (fun r => r) := fnKeeps_P' keeps_id fun _ => rfl
theorem keepsP_ctrlIn : FnKeeps InvQ ctrlInApply := fnKeeps_P' keeps_ctrlIn fun x => by simp [ctrlInApply]
theorem keepsP_ctrl2 : FnKeeps InvQ ctrl2Apply := fnKeeps_P' keeps_ctrl2 fun x => by
  have a1 : ((0x778 : UInt16) == 0x499) = false := by decide
  have a2 : ((0x778 : UInt16) == 0x45) = false := by decide
  simp only [ctrl2Apply, a1, a2, Bool.false_and, Bool.cond_false]
theorem keepsP_hole : FnKeeps InvQ holeApply := fnKeeps_P' keeps_hole fun x => by simp [holeApply]

/-! ## The leaves -/

theorem out778_all : (([spec_topScore, spec_fireball, spec_blockMT, spec_blockObjs, spec_miscCore, spec_cannons,
    spec_whirl, spec_flagpole, spec_colorRot, spec_bbox, spec_starPal, spec_initScroll,
    spec_offs1, spec_offs2, spec_sh2a, spec_sh2b, spec_sh3a, spec_sh3b, spec_spr1, spec_sprT0,
    spec_sprT1].all out778) = true) := by native_decide

theorem out778_of {L : Spec} (h : L ∈ [spec_topScore, spec_fireball, spec_blockMT, spec_blockObjs, spec_miscCore,
    spec_cannons, spec_whirl, spec_flagpole, spec_colorRot, spec_bbox, spec_starPal, spec_initScroll,
    spec_offs1, spec_offs2, spec_sh2a, spec_sh2b, spec_sh3a, spec_sh3b, spec_spr1, spec_sprT0,
    spec_sprT1] := by simp) : out778 L = true :=
  List.all_eq_true.mp out778_all L h

theorem out778_inv : invSpecs.all out778 = true := by native_decide

theorem keepsP_idx (i : Nat) (hi : i < invSpecs.length) : LeafKeeps InvQ invSpecs[i] :=
  keeps_P (invS_keeps_idx i hi) (List.all_eq_true.mp out778_inv _ (List.getElem_mem hi))

/-- `sh1` writes `$778`, but its post gives `$778 < $80` (`E₀`). -/
theorem keepsP_sh1 {l1 l2 : Nat} (b1 : l1 ≤ 0x400) (b2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvQ x ∧ E₀ l1 l2 x) (fun x => InvQ x ∧ E₀ l1 l2 x) spec_sh1 :=
  fun x y hx hq hfr =>
    let h := keeps_sh1 b1 b2 x y ⟨hx.1.1, hx.2⟩ hq hfr
    ⟨⟨h.1, h.2.2.2⟩, h.2⟩

/-- Every post alternative of `L` bounds `$778` below `$80`. -/
def post778 (L : Spec) : Bool :=
  L.qalts.all fun cs => (L.pre ++ cs).any fun c =>
    c.1 == 0x778 && (List.range 256).all fun n => !c.2.mem n.toUInt8 || decide (n < 0x80)

theorem lt778_of_Q {L : Spec} (h : post778 L = true) {x y : Ram} (hq : L.Q x y) : y 0x778 < 0x80 := by
  obtain ⟨cs, hcs, hall⟩ := hq
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp h cs hcs)
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have := hall c hc
  rw [hb.1] at this
  have := lt_of_memB hb.2 this
  exact UInt8.lt_iff_toNat_lt.mpr (by simpa using this)

/-! ## The UpdateScreen call (`Reader.stage_updateScreen`): its two obligations for `InvQ` -/

/-- No cell of `InvS` but `spec_ctlInv`'s `$778` (index 15) is in the call's footprint (`$00`, `$01`, `$0778`) or
its stack area (`$1F8`-`$1FC`). -/
theorem invS_cells_us : ((List.range invSpecs.length).all fun j => j == 15 || (invSpecs[j]!.cells.all fun c =>
    !Reader.usF c && !stackB 0xFC (3 + 2) c && decide (c < 0x800))) = true := by native_decide

theorem bitsB8 {a b : UInt8} (k : a &&& 0xFB = b &&& 0xFB) (h : b &&& 0xB8 = 0x10) : a &&& 0xB8 = 0x10 := by
  revert k h; bv_decide

theorem lt80_of_and {v : UInt8} (h : v &&& 0x80 = 0) : v < 0x80 := by revert h; bv_decide

theorem pUS {l1 l2 : Nat} : ∀ x, (InvQ x ∧ E₁ l1 l2 x) → Reader.USPre l1 l2 x := fun _ h => h.2

/-- **The call keeps `InvQ` and takes `E₁` to `E₂`**: `Committed` by `committed_call`, the selector and
`InvS` by the frame, `$778 < $80` by the post. -/
theorem kUS {l1 l2 : Nat} : ∀ x y, (InvQ x ∧ E₁ l1 l2 x) → Reader.USPost x y →
    (∀ a : UInt16, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC (3 + 2) a → y a = x a) →
    InvQ y ∧ E₂ l1 l2 y := by
  intro x y hx hq hfr
  have hc : ∀ j (hj : j < invSpecs.length), j ≠ 15 → ∀ c ∈ invSpecs[j].cells, y c = x c := fun j hj e c hc => by
    have h0 := List.all_eq_true.mp invS_cells_us j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, e, false_or, getElem!_pos invSpecs j hj] at h0
    have := List.all_eq_true.mp h0 c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    exact hfr c h3 h1 fun hs => by rw [(stackB_iff _ _ _).mpr hs] at h2; cases h2
  have e773 : y 0x773 = x 0x773 := hfr _ (by decide) (by decide) (by simp [stackArea])
  have hS : InvS y := fun j hj => by
    by_cases e : j = 15
    · subst e
      have h15 := hx.1.1 15 hj
      rw [ctl_idx, ctl_P_iff] at h15 ⊢
      have e779 : y 0x779 = x 0x779 := hfr _ (by decide) (by decide) (by simp [stackArea])
      refine ⟨?_, by rw [e779]; exact h15.2⟩
      exact bitsB8 hq.2.1 h15.1
    · exact invSpecs[j].P_congr (hc j hj e) (hx.1.1 j hj)
  refine ⟨⟨hS, lt80_of_and hq.1⟩,
    Reader.committed_call x y hx.2 hfr, ?_⟩
  rw [Sel, e773]
  rcases hx.2.2.2.2.2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- An entry condition on the cells `$778` and `$776` only, from the predicate `f` on their values. -/
theorem P_of_cond {L : Spec} (f : UInt16 → UInt8 → Bool) (hc : L.cases = [])
    (hb : (L.pre.all fun c => (List.range 256).all fun n => !f c.1 n.toUInt8 || c.2.mem n.toUInt8) = true)
    {x : Ram} (hx : ∀ c ∈ L.pre, f c.1 (x c.1) = true) : L.P x := by
  refine ⟨[], by simp [Spec.alts, hc], fun c hc' => ?_⟩
  rw [List.append_nil] at hc'
  have e := List.all_eq_true.mp (List.all_eq_true.mp hb c hc') (x c.1).toNat
    (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x c.1).toNat.toUInt8 = x c.1 := UInt8.ofNat_toNat
  rw [ex, hx c hc'] at e
  simpa using e

def tailF (p : Bool) (a : UInt16) (v : UInt8) : Bool :=
  (a == 0x778 && decide (v < 0x80)) || (a == 0x776 && ((v &&& 1 != 0) == p))

theorem tail_checks : spec_sprT0.cases = [] ∧ spec_sprT1.cases = [] ∧
    (spec_sprT0.pre.all fun c => (List.range 256).all fun n => !tailF false c.1 n.toUInt8 || c.2.mem n.toUInt8) = true ∧
    (spec_sprT1.pre.all fun c => (List.range 256).all fun n => !tailF true c.1 n.toUInt8 || c.2.mem n.toUInt8) = true ∧
    (spec_sprT0.pre.all fun c => c.1 == 0x778 || c.1 == 0x776) = true ∧
    (spec_sprT1.pre.all fun c => c.1 == 0x778 || c.1 == 0x776) = true := by native_decide

theorem tailF_of {p : Bool} {x : Ram} (h1 : x 0x778 < 0x80) (h2 : paused x = p) {a : UInt16}
    (ha : (a == 0x778 || a == 0x776) = true) : tailF p a (x a) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with rfl | rfl
  · simp [tailF, h1]
  · simp only [paused] at h2; simp [tailF, h2]

theorem preP_sprT0 : LeafPre (fun x => InvQ x ∧ paused x = false) spec_sprT0 := fun x hx =>
  P_of_cond (tailF false) tail_checks.1 tail_checks.2.2.1 fun c hc =>
    tailF_of hx.1.2 hx.2 (List.all_eq_true.mp tail_checks.2.2.2.2.1 c hc)

theorem preP_sprT1 : LeafPre (fun x => InvQ x ∧ paused x = true) spec_sprT1 := fun x hx =>
  P_of_cond (tailF true) tail_checks.2.1 tail_checks.2.2.2.1 fun c hc =>
    tailF_of hx.1.2 hx.2 (List.all_eq_true.mp tail_checks.2.2.2.2.2 c hc)

theorem disj_tail : (invSpecs.all fun L' => disjB spec_sprT0 L') = true ∧
    (invSpecs.all fun L' => disjB spec_sprT1 L') = true := by native_decide

theorem keepsP_sprT0 : LeafKeeps2 (fun x => InvQ x ∧ paused x = false) InvQ spec_sprT0 :=
  fun x y hx hq hfr => ⟨invS_keeps_of (I := fun x => paused x = false) _ disj_tail.1 x y ⟨hx.1.1, hx.2⟩ hq hfr,
    by rw [keep778 out778_of hfr]; exact hx.1.2⟩

theorem keepsP_sprT1 : LeafKeeps2 (fun x => InvQ x ∧ paused x = true) InvQ spec_sprT1 :=
  fun x y hx hq hfr => ⟨invS_keeps_of (I := fun x => paused x = true) _ disj_tail.2 x y ⟨hx.1.1, hx.2⟩ hq hfr,
    by rw [keep778 out778_of hfr]; exact hx.1.2⟩

/-- **`InvQ ∧ E₀` is satisfiable** (1-1's limits), with empty buffers. -/
theorem invQ_sat : ∃ x, InvQ x ∧ E₀ 52 33 x :=
  let ⟨x, h1, h2⟩ := invS_sat; ⟨x, ⟨h1, h2.2.2⟩, h2⟩

/-- **And with a record queued in buffer 1** (offset 7). -/
theorem invQ_sat_rec : ∃ x, InvQ x ∧ E₀ 52 33 x ∧ x 0x300 = 7 ∧ x 0x301 ≠ 0 :=
  let ⟨x, h1, h2, h3⟩ := invS_sat_rec; ⟨x, ⟨h1, h2.2.2⟩, h2, h3⟩

/-! ## `GameCoreRoutine`'s test of `$772`: no writes -/

theorem disj_eng : (invSpecs.all fun L' => disjB spec_engPre L') = true ∧
    (invSpecs.all fun L' => disjB spec_engSkip L') = true := by native_decide

theorem out_eng : out778 spec_engPre = true ∧ out778 spec_engSkip = true := by native_decide

theorem keepsP_engPre : LeafKeeps2 (fun x => InvQ x ∧ 3 ≤ x 0x772) InvQ spec_engPre :=
  fun x y hx hq hfr => ⟨invS_keeps_of (I := fun x => 3 ≤ x 0x772) _ disj_eng.1 x y ⟨hx.1.1, hx.2⟩ hq hfr,
    by rw [keep778 out_eng.1 hfr]; exact hx.1.2⟩

theorem keepsP_engSkip : LeafKeeps2 (fun x => InvQ x ∧ x 0x772 < 3) InvQ spec_engSkip :=
  fun x y hx hq hfr => ⟨invS_keeps_of (I := fun x => x 0x772 < 3) _ disj_eng.2 x y ⟨hx.1.1, hx.2⟩ hq hfr,
    by rw [keep778 out_eng.2 hfr]; exact hx.1.2⟩

theorem disj_gtIdle : (invSpecs.all fun L' => disjB spec_gtIdle L') = true ∧ out778 spec_gtIdle = true := by
  native_decide

theorem keepsP_gtIdle : LeafKeeps2 (fun x => InvQ x ∧ gtIdle x) InvQ spec_gtIdle :=
  fun x y hx hq hfr => ⟨invS_keeps_of (I := gtIdle) _ disj_gtIdle.1 x y ⟨hx.1.1, hx.2⟩ hq hfr,
    by rw [keep778 disj_gtIdle.2 hfr]; exact hx.1.2⟩

end Smb.Sim

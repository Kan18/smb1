import Smb.Sim.LeafDone
import Smb.Sim.ScrollSeg
import Smb.Sim.Leaf.SoundM
import Smb.Sim.ShellBuf
import Smb.Sim.RomLeaves

/-!
# A concrete run invariant for the spike, and its RAM-only facts

`InvS`: the entry conditions of the lifted leaves (`invSpecs`), all at once. They are spike
restrictions on the play state (no star, no fire flower, ground or underground area, no block objects,
no misc. objects, no cannons, ...).

The VRAM buffers are **not** in `InvS`: they are the entry predicates `E₀ l1 l2` at `$8082`
(`Committed l1 l2`: both buffers hold a record chain ending at their offsets, the selector `$773 ∈ {0, 6}`,
`$778 < $80`), `E₁ l1 l2` at `$80C3` (`USPre`: the pointer `$00/$01` at the selected buffer) and
`E₂ l1 l2` from `$80C6` to `$80E4` (`Committed` and the selector). The run theorem assumes `E₀` of its entry
state only. The limits are parameters (1-1: `l1 = 52`, `l2 = 33`); the shell needs `l1 ≤ $3E`, `l2 ≤ $400`.

Proved here, for `InvS`, `E₀`:
* `FnKeeps` for every proved functional segment (`set $789`, identity, `onGroundApply`, `scrollApply`);
* `LeafPre` and `LeafKeeps` for every lifted leaf; `LeafKeeps2` for `InitScroll` with `E₀`;
* satisfiability: `invS_sat` (a RAM with `InvS ∧ E₀`, empty buffers), `invS_sat_rec` (the same with a palette
  record in buffer 1), `invS_sat₁` (with `InvS ∧ E₁`).
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play Smb.Routine

/-! ## Generic: invariants made of leaf entry conditions -/

/-- The cells a spec's entry condition reads. -/
def _root_.Smb.Sim.Leaf.Spec.cells (L : Spec) : List UInt16 := (L.pre ++ L.alts.flatten).map (·.1)

theorem _root_.Smb.Sim.Leaf.Spec.P_congr (L : Spec) {x y : Ram} (h : ∀ c ∈ L.cells, y c = x c)
    (hx : L.P x) : L.P y := by
  obtain ⟨cs, hcs, hall⟩ := hx
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have hm : c.1 ∈ L.cells := by
    simp only [Spec.cells, List.mem_map, List.mem_append, List.mem_flatten]
    rcases List.mem_append.mp hc with h | h
    · exact ⟨c, Or.inl h, rfl⟩
    · exact ⟨c, Or.inr ⟨cs, hcs, h⟩, rfl⟩
  rw [h _ hm]; exact hall c hc

/-- `L'`'s cells are outside what `L` may write (its footprint and its stack area). -/
def disjB (L L' : Spec) : Bool :=
  L'.cells.all fun c => decide (c < 0x800) && !L.F c && !stackB L.s (L.depth + 2) c

theorem keep_of_disj {L L' : Spec} (hd : disjB L L' = true) {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a)
    (hx : L'.P x) : L'.P y := by
  refine L'.P_congr (fun c hc => ?_) hx
  have := List.all_eq_true.mp hd c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact hfr c h1 h2 (fun hs => by rw [(stackB_iff _ _ _).mpr hs] at h3; cases h3)

theorem P_of_Q {L : Spec} (hp : L.post = none) {x y : Ram} (h : L.Q x y) : L.P y := by
  simp only [Spec.Q, Spec.qalts, hp, Option.getD_none] at h
  exact h

/-! ## The spike invariant -/

private instance : Inhabited Spec := ⟨spec_initScroll⟩

/-- **Not a leaf**: four run-invariant clauses that `PlayerBGCollision`'s head hit needs (`HP`, the part
from `Ok`, clauses `player` and `active`): `SprDataOffset_Ctrl $3EE ≤ 1`, `CurrentPlayer $753 ≤ 1`,
`VineFlagOffset $398 = 0`; and `PlayerSize $754 ≤ 1`, which the collision table needs to bound the head row `$02`. Written as a `Spec` so that `InvS`'s generic facts (`invSpecs_ok`, the `invS_cells_*`
write checks of the functional segments) cover it. Its config protects all of RAM, so as a writer it writes
nothing; its table is never computed. -/
def spec_bgcInv : Spec where
  site := 0xB15A
  s := 0
  depth := 0
  pre := [(0x3EE, .set [0, 1]), (0x753, .set [0, 1]), (0x398, .set [0]), (0x754, .set [0, 1])]
  text := "entry B15A 0\nprot 0 7ff"
  dom := []

/-- Not a leaf: two run-invariant clauses `PlayerGfxHandler` (`$AF16`) needs. `$6E4` = 4: the player's sprite
offset, which the safety table of the L10 and the gfx tables assume; only the sprite shuffler (in `spr1`)
writes it, and it keeps 4 there (`4 < $28`). `$711` = 0: no fireball-throw pose pending, so the handler draws
Mario once; `$711` is set only by the fireball throw (`$B65A`, fire power, excluded by `$756 ∈ {0, 1}`) and
cleared by the handler. -/
def spec_gfxInv : Spec where
  site := 0xAF16
  s := 0
  depth := 0
  pre := [(0x6E4, .set [4]), (0x711, .set [0])]
  text := "entry AF16 0\nprot 0 7ff"
  dom := []

/-- Not a leaf: the run-invariant clause `RunGameTimer`'s tick (`$B74F`) needs. `$137`, `$138`: the digit modifiers
of the clock's tens and hundreds (`DigitModifier+3`, `+4`); the tick adds its borrows to them, so with them 0 the new
clock is `clockTick` of the old. Every writer (`AddToScore` callers, `GiveOneCoin`, the flagpole and timer tallies,
the tick itself) calls `DigitsMathRoutine`, whose `EraseDMods` loop (`$8F7C`) zeroes `$133`-`$139` before the
handler returns; `InitializeMemory` clears them at boot. -/
def spec_timerInv : Spec where
  site := 0xB74F
  s := 0
  depth := 0
  pre := [(0x137, .set [0]), (0x138, .set [0])]
  text := "entry B74F 0\nprot 0 7ff"
  dom := []

/-- Not a leaf: the final `Ok`'s clauses `ctrl778` (`$778` bit 4 set, bits 3 and 5 clear; with `$778 < $80`:
`$10–$17`, `$50–$57`) and `mask779` (`$779 ∈ {0, 6, $1E}`). The same cells and
sets as `spec_sh1`'s entry (`ctlInv_pre`). Writers in the run: `sh1` (the NMI's `$778 &= $7F`, `$779` mask),
the upload reader (`$778` bit 2), `ScrollHandler` (`$778` bit 0). -/
def S778 : Smb.Abs.VS := .set [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57]
def S779 : Smb.Abs.VS := .set [0x00, 0x06, 0x1E]

def spec_ctlInv : Spec where
  site := 0x8082
  s := 0
  depth := 0
  pre := [(0x778, S778), (0x779, S779)]
  text := "entry 8082 0\nprot 0 7ff"
  dom := []

/-- Not a leaf: the final `Ok`'s clause `shuffle` in its play form:
`$6E0 ≤ 2`, `$6E1–$6E3 = $58 $48 $38`, `$6E4–$6F2` row `$6E0` of the rotation table, `$6F3` the row's or 0. The
cases are `spec_spr1`'s. Implies `spec_gfxInv`'s `$6E4 = 4`. Written by `InitializeGame`/the area setup before play
(not in the handler run); in the run only by the sprite shuffler in `spr1`. -/
def spec_shufInv : Spec where
  site := 0x8138
  s := 0
  depth := 0
  pre := []
  text := "entry 8138 0\nprot 0 7ff"
  dom := []
  cases := spec_spr1.cases

/-- Index 6, formerly `spec_flagpole` (`$1B` ≠ `$30`): no clause (`P` = `True`). The flag is now a case of the
handler run (`Flag/Done.lean`, `flag_stage`, `Segs.flagPost`); kept so indices 7–16 stay. -/
def spec_none6 : Spec where
  site := 0x8082
  s := 0
  depth := 0
  pre := []
  text := "entry 8082 0\nprot 0 7ff"
  dom := []

def invSpecs : List Spec :=
  [spec_fireball, spec_blockMT, spec_blockObjs, spec_miscCore, spec_cannons, spec_whirl, spec_none6,
   spec_bbox, spec_starPal, spec_topScore, spec_initScroll, spec_sound, spec_bgcInv, spec_gfxInv, spec_timerInv,
   spec_ctlInv, spec_shufInv]

def InvS (x : Ram) : Prop := ∀ i (h : i < invSpecs.length), invSpecs[i].P x

/-- Every pair of distinct leaves: one does not write the other's cells; and no leaf has a separate post. -/
theorem invSpecs_ok :
    ((List.range invSpecs.length).all fun i => (List.range invSpecs.length).all fun j =>
      i == j || disjB invSpecs[i]! invSpecs[j]!) = true ∧
    (invSpecs.all fun L => L.post.isNone) = true := by native_decide

theorem invS_keeps_idx (i : Nat) (hi : i < invSpecs.length) : LeafKeeps InvS invSpecs[i] := by
  intro x y hx hq hfr j hj
  by_cases e : j = i
  · subst e
    have := List.all_eq_true.mp invSpecs_ok.2 _ (List.getElem_mem hj)
    exact P_of_Q (by simpa using this) hq
  · have h1 := List.all_eq_true.mp invSpecs_ok.1 i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    have ne : (i == j) = false := by simpa using (Ne.symm e)
    rw [ne, Bool.false_or, getElem!_pos invSpecs i hi, getElem!_pos invSpecs j hj] at h2
    exact keep_of_disj h2 hfr (hx j hj)

theorem invS_pre_idx (i : Nat) (hi : i < invSpecs.length) : LeafPre InvS invSpecs[i] := fun _ hx => hx i hi

/-- A leaf that writes none of `InvS`'s cells keeps it. -/
theorem invS_keeps_of (L : Spec) {I : Ram → Prop}
    (hd : (invSpecs.all fun L' => disjB L L') = true) : LeafKeeps2 (fun x => InvS x ∧ I x) InvS L := by
  intro x y hx _ hfr j hj
  exact keep_of_disj (List.all_eq_true.mp hd _ (List.getElem_mem hj)) hfr (hx.1 j hj)

/-! ## Entry predicates (the VRAM buffers) -/

/-- The selector `$773` names buffer 1 (0) or buffer 2 (6). -/
def Sel (x : Ram) : Prop := x 0x773 = 0 ∨ x 0x773 = 6

/-- At `$8082`: both VRAM buffers committed, the selector at buffer 1 or 2, and NMIs not being re-enabled
through `$778` bit 7. -/
def E₀ (l1 l2 : Nat) (x : Ram) : Prop := Smb.Committed.Committed l1 l2 x ∧ Sel x ∧ x 0x778 < 0x80

/-- At `$80C3`: the entry condition of the whole UpdateScreen call. -/
def E₁ (l1 l2 : Nat) (x : Ram) : Prop := Reader.USPre l1 l2 x

/-- From the upload's return (`$80C6`) to the clear's end (`$80E4`): both buffers committed, the selector at
buffer 1 or 2. -/
def E₂ (l1 l2 : Nat) (x : Ram) : Prop := Smb.Committed.Committed l1 l2 x ∧ Sel x

theorem disj_E₀_initScroll : (spec_initScroll.F 0x773 || stackB spec_initScroll.s (spec_initScroll.depth + 2) 0x773 ||
    spec_initScroll.F 0x301 || stackB spec_initScroll.s (spec_initScroll.depth + 2) 0x301 ||
    spec_initScroll.F 0x778 || stackB spec_initScroll.s (spec_initScroll.depth + 2) 0x778) = false := by
  native_decide

theorem notStack {L : Spec} {a : UInt16} (h : stackB L.s (L.depth + 2) a = false) :
    ¬ stackArea L.s (L.depth + 2) a := fun hs => by rw [(stackB_iff _ _ _).mpr hs] at h; cases h

theorem bufOut_initScroll : bufOut spec_initScroll [] = true := by native_decide

theorem keeps_initScroll {l1 l2 : Nat} (h1 : l1 ≤ 0x400) (h2 : l2 ≤ 0x400) :
    LeafKeeps2 (fun x => InvS x ∧ E₀ l1 l2 x) (fun x => InvS x ∧ E₀ l1 l2 x) spec_initScroll := by
  intro x y hx hq hfr
  refine ⟨invS_keeps_idx 10 (by decide) x y hx.1 hq hfr, ?_⟩
  have d := disj_E₀_initScroll
  simp only [Bool.or_eq_false_iff] at d
  obtain ⟨⟨⟨⟨⟨d1, d2⟩, -⟩, -⟩, d5⟩, d6⟩ := d
  obtain ⟨e1, e2, e3⟩ := hx.2
  refine ⟨committed_of_frame bufOut_initScroll h1 h2 e1 hfr, ?_, ?_⟩
  · rw [Sel, hfr _ (by decide) d1 (notStack d2)]; exact e2
  · rw [hfr _ (by decide) d5 (notStack d6)]; exact e3

theorem pre_initScroll {l1 l2 : Nat} : LeafPre (fun x => InvS x ∧ E₀ l1 l2 x) spec_initScroll := fun x hx => hx.1 10 (by decide)

theorem disj_colorRot : (invSpecs.all fun L' => disjB spec_colorRot L') = true := by native_decide

theorem keeps_colorRot : LeafKeeps InvS spec_colorRot := by
  intro x y hx hq hfr
  exact invS_keeps_of (I := fun _ => True) _ disj_colorRot x y ⟨hx, trivial⟩ hq hfr

/-! ## The proved functional segments keep `InvS` -/

def junkB (i : UInt16) : Bool := decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9))

theorem not_junk {i : UInt16} (h : junkB i = false) : ¬ Junk i := by
  simp only [junkB, Junk] at *; revert h; bv_decide

/-- `f` leaves `InvS`'s cells alone (outside `Junk`, where they all are) ⇒ `FnKeeps InvS f`. -/
theorem fnKeeps_invS {f : Ram → Ram} (hc : ∀ L ∈ invSpecs, ∀ c ∈ L.cells, junkB c = false ∧ ∀ x, f x c = x c) :
    FnKeeps InvS f := by
  intro x y hx hag j hj
  refine invSpecs[j].P_congr (fun c hc' => ?_) (hx j hj)
  obtain ⟨h1, h2⟩ := hc _ (List.getElem_mem hj) c hc'
  rw [hag c (not_junk h1), h2]

/-- The cells `onGroundApply` and `scrollApply` may write. -/
def ogW : List UInt16 := [0x6FF, 0x400, 0x86, 0x6D, 0x705, 0x57, 0x700, 0x33, 0x70C, 0x703, 0x45]
def scW : List UInt16 :=
  [0x3A1, 0x86, 0x6D, 0x57, 0x6FF, 0x775, 0x73D, 0x71C, 0x73F, 0x71A, 0x71D, 0x71B, 0x795, 0x778]

theorem invS_cells_ok : (invSpecs.all fun L => L.cells.all fun c =>
    !junkB c && !ogW.contains c && (!scW.contains c || c == 0x778) && c != 0x789) = true := by native_decide

theorem onGroundApply_keep (r : Ram) (i : UInt16) (h : ogW.contains i = false) : onGroundApply r i = r i := by
  simp only [ogW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := h
  unfold onGroundApply mphApply fricApply animApply
  simp only [Ram.set, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, ite_false]
  split <;> simp [Ram.set, n8, n9, n10, n11, n5, n6]

set_option maxRecDepth 20000 in
theorem scrollApply_keep (r : Ram) (i : UInt16) (hj : junkB i = false) (h : scW.contains i = false) :
    scrollApply r i = r i := by
  simp only [scW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := h
  unfold scrollApply
  simp only [junkB] at hj
  simp only [hj, Bool.cond_false]
  have hs : (i == 0) = false ∧ (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F2) = false ∧ (i == 0x1F3) = false ∧ (i == 0x1F4) = false ∧ (i == 0x1F5) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hj; bv_decide)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hs
  sym_exec [scrollRam, gxoRam, scrMid, s1, s2, s3, s4, s5, s6, s7, s8, s9, n1, n2, n3, n4,
    n5, n6, n7, n8, n9, n10, n11, n12, n13, n14]

theorem cell_facts {L : Spec} (hL : L ∈ invSpecs) {c : UInt16} (hc : c ∈ L.cells) :
    junkB c = false ∧ ogW.contains c = false ∧ (scW.contains c = false ∨ c = 0x778) ∧ c ≠ 0x789 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_ok L hL) c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem keeps_ground : FnKeeps InvS onGroundApply :=
  fnKeeps_invS fun _ hL _ hc => let h := cell_facts hL hc; ⟨h.1, fun x => onGroundApply_keep x _ h.2.1⟩

/-- `spec_ctlInv`'s condition, readable: `$778 & $B8 = $10`, `$779 ∈ {0, 6, $1E}`. -/
def CtlOk (x : Ram) : Prop := x 0x778 &&& 0xB8 = 0x10 ∧ (x 0x779 = 0 ∨ x 0x779 = 6 ∨ x 0x779 = 0x1E)

theorem s778_range : (List.range 256).all (fun n =>
    S778.mem n.toUInt8 == (n.toUInt8 &&& 0xB8 == 0x10)) = true := by native_decide

theorem s778_iff (v : UInt8) : S778.mem v = true ↔ v &&& 0xB8 = 0x10 := by
  have e := List.all_eq_true.mp s778_range v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex, beq_iff_eq] at e
  rw [e, beq_iff_eq]

theorem s779_iff (v : UInt8) : S779.mem v = true ↔ (v = 0 ∨ v = 6 ∨ v = 0x1E) := by
  simp only [S779, Smb.Abs.VS.mem, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    or_assoc]

theorem ctl_P_iff (x : Ram) : spec_ctlInv.P x ↔ CtlOk x := by
  simp only [Spec.P, Spec.alts, show spec_ctlInv.cases = [] from rfl, show spec_ctlInv.pre = [(0x778, S778),
    (0x779, S779)] from rfl, List.isEmpty_nil, ite_true, List.mem_singleton, exists_eq_left, List.append_nil,
    List.forall_mem_cons, List.mem_singleton, forall_eq]
  rw [s778_iff, s779_iff, CtlOk]

/-- Only `spec_ctlInv` (index 15) has `$778` among its cells. -/
theorem ctl_cells_only : ((List.range invSpecs.length).all fun j => j == 15 ||
    (invSpecs[j]!.cells.all fun c => c != 0x778)) = true := by native_decide

theorem not778 {j : Nat} (hj : j < invSpecs.length) (h15 : j ≠ 15) {c : UInt16} (hc : c ∈ invSpecs[j].cells) :
    c ≠ 0x778 := by
  have e := List.all_eq_true.mp ctl_cells_only j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, beq_iff_eq, h15, false_or, getElem!_pos invSpecs j hj] at e
  have := List.all_eq_true.mp e c hc
  simpa using this

theorem ctl_idx : invSpecs[15]'(by decide) = spec_ctlInv := rfl

/-- `ScrollHandler` changes `$778` only in bit 0, which `ctrl778` does not read. -/
theorem keeps_scroll : FnKeeps InvS scrollApply := by
  intro x y hx hag j hj
  by_cases e : j = 15
  · subst e
    have hP := hx 15 hj
    rw [ctl_idx, ctl_P_iff] at hP ⊢
    unfold CtlOk at hP ⊢
    have n8 : ¬ Junk 0x778 := by simp [Junk]
    have n9 : ¬ Junk 0x779 := by simp [Junk]
    have k9 : scrollApply x 0x779 = x 0x779 := scrollApply_keep x _ (by decide) (by decide)
    have k8 := scrollApply_778 x
    rw [hag 0x778 n8, hag 0x779 n9, k9]
    refine ⟨?_, hP.2⟩
    have := hP.1
    revert this k8
    generalize scrollApply x 0x778 = a
    generalize x 0x778 = b
    intro h1 h2; bv_decide
  · refine invSpecs[j].P_congr (fun c hc => ?_) (hx j hj)
    have h := cell_facts (List.getElem_mem hj) hc
    have hs : scW.contains c = false := h.2.2.1.resolve_right (not778 hj e hc)
    rw [hag c (not_junk h.1), scrollApply_keep x _ h.1 hs]

theorem keeps_set789 : FnKeeps InvS (fun r => r.set 0x789 0x18) :=
  fnKeeps_invS fun _ hL _ hc => let h := cell_facts hL hc; ⟨h.1, fun x => by simp [Ram.set, h.2.2.2]⟩

theorem keeps_id : FnKeeps InvS (fun r => r) :=
  fnKeeps_invS fun _ hL _ hc => ⟨(cell_facts hL hc).1, fun _ => rfl⟩

/-! ## Satisfiable -/

/-- A Boolean form of `Spec.P`. -/
def _root_.Smb.Sim.Leaf.Spec.Pb (L : Spec) (x : Ram) : Bool :=
  L.alts.any fun cs => (L.pre ++ cs).all fun c => c.2.mem (x c.1)

theorem _root_.Smb.Sim.Leaf.Spec.P_of_Pb (L : Spec) {x : Ram} (h : L.Pb x = true) : L.P x := by
  simp only [Spec.Pb, List.any_eq_true, List.all_eq_true] at h
  exact h

/-- Row 0 of the sprite-offset rotation (`$6E0`–`$6F3`). -/
def shufRow0 : List UInt8 :=
  [0, 0x58, 0x48, 0x38, 0x04, 0x30, 0x48, 0x60, 0x78, 0x90, 0xa8, 0xc0, 0xd8, 0xe8, 0x24, 0xf8, 0xfc, 0x28, 0x2c, 0x90]
def satShuf (x : UInt16) : UInt8 := shufRow0.getD (x.toNat - 0x6E0) 0

def satW (x : UInt16) : UInt8 :=
  if x = 0x74E then 1 else if x = 0x778 then 0x10 else if 0x6E0 ≤ x ∧ x ≤ 0x6F3 then satShuf x else 0
def satW₁ (x : UInt16) : UInt8 :=
  if x = 0x74E then 1 else if x = 0 then 1 else if x = 1 then 3 else if x = 0x778 then 0x10
  else if 0x6E0 ≤ x ∧ x ≤ 0x6F3 then satShuf x else 0
/-- `satW` with one palette record in buffer 1 (`$3F10`, 4 bytes; `GetPlayerColors`' form), offset 7. -/
def satR (x : UInt16) : UInt8 :=
  if x = 0x300 then 7 else if x = 0x301 then 0x3F else if x = 0x302 then 0x10 else if x = 0x303 then 4
  else if x = 0x304 then 0x22 else if x = 0x305 then 0x16 else if x = 0x306 then 0x27 else if x = 0x307 then 0x18
  else satW x

theorem invS_of_Pb {x : Ram} (h : (invSpecs.all fun L => L.Pb x) = true) : InvS x :=
  fun i hi => invSpecs[i].P_of_Pb (List.all_eq_true.mp h _ (List.getElem_mem hi))

theorem sat_checks : (invSpecs.all fun L => L.Pb satW) = true ∧ (invSpecs.all fun L => L.Pb satW₁) = true ∧
    (invSpecs.all fun L => L.Pb satR) = true ∧ Smb.Committed.committedB 52 33 satW = true ∧
    Smb.Committed.committedB 52 33 satW₁ = true ∧ Smb.Committed.committedB 52 33 satR = true := by native_decide

/-- **`InvS ∧ E₀` is satisfiable** (so the entry assumption of the run theorem is not vacuous): empty buffers. -/
theorem invS_sat : ∃ x, InvS x ∧ E₀ 52 33 x :=
  ⟨satW, invS_of_Pb sat_checks.1, Smb.Committed.committed_of_B sat_checks.2.2.2.1, Or.inl (by simp [satW]),
    by simp [satW]⟩

/-- **With a record queued**: buffer 1 holds a palette record (offset 7), `InvS ∧ E₀` still holds. -/
theorem invS_sat_rec : ∃ x, InvS x ∧ E₀ 52 33 x ∧ x 0x300 = 7 ∧ x 0x301 ≠ 0 :=
  ⟨satR, invS_of_Pb sat_checks.2.2.1, ⟨Smb.Committed.committed_of_B sat_checks.2.2.2.2.2,
    Or.inl (by simp [satR, satW]), by simp [satR, satW]⟩, by simp [satR], by simp [satR]⟩

theorem invS_sat₁ : ∃ x, InvS x ∧ E₁ 52 33 x :=
  ⟨satW₁, invS_of_Pb sat_checks.2.1, Smb.Committed.committed_of_B sat_checks.2.2.2.2.1, by decide, by decide,
    by simp [satW₁], Or.inl ⟨by simp [satW₁], by simp [satW₁], by simp [satW₁]⟩⟩

end Smb.Sim

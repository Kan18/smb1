import Smb.Sim.HandlerRun
import Smb.Sim.SpikeP
import Smb.Sim.Writer.Buf2

/-!
# The spike's handler run, at its concrete invariant

**Run invariant** `InvP x := InvQ x ∧ BufP x`:
* `InvQ` (SpikeP.lean): `InvS` (the lifted leaves' entry conditions) and `$778 < $80`;
* `BufP x := Committed 52 33 x ∧ Sel x`: both VRAM buffers hold a committed record chain within 1-1's limits
  (`Committed`), and the selector `$773 ∈ {0, 6}`.

So the buffer fact is inductive: assumed at `$8082`, returned at `$8178`. The entry predicate `E₀ 52 33` of the
generic `handler_run` follows from `InvP` (`e0_of`).

How each piece keeps `BufP`:
* the shell (`$8082`-`$80E4`): through the entry predicates `E₀`/`E₁`/`E₂`, which carry `Committed` and the
  selector (`bufE₀`/`bufE₁`/`bufE₂`); the upload by `committed_call`, the clear by `committed_clear1/2`
  (both already in the `E` facts);
* `ColorRotation` (`$AF38`): `stSegC_colorRot` (a clean piece; `kCR_P` is its keeps obligation);
* every other proved piece: by the frame. `BufP` reads only `bufCells` = `$0300`-`$037F` and `$0773`
  (`bufP_congr`: buffer 1 with `lim1 ≤ $3E` reads `$0300`-`$033F` (`buf1_keep_lo`), buffer 2 with `lim2 ≤ $3C`
  reads `$0340`-`$037F` (`buf2_keep_7F`)), and no proved model function (`buf_*`) or other lifted leaf
  (`bufOut_*`, footprint and stack area) writes a cell of `bufCells`.

`facts_spike`: every `Facts` field for `InvP`. `spike_run_11`: the clean handler run from `Stage InvP` to
`Stage InvP`, given only the open segments `Segs`. `invP_sat`, `invP_sat_rec`: `InvP` is satisfiable, with empty
buffers and with a record in buffer 1.
-/
namespace Smb.Sim.Spike
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Committed

/-! ## The buffer clause -/

/-- The cells `BufP` reads (at 1-1's limits): `$0300`-`$037F` and the selector `$0773`. -/
def bufCells : List UInt16 := (List.range 0x80).map (fun i => (0x300 + i).toUInt16) ++ [0x773]

/-- Both VRAM buffers committed at 1-1's limits, the selector at buffer 1 or 2. -/
def BufP (x : Ram) : Prop := Committed 52 33 x ∧ Sel x

/-- **The spike's run invariant.** -/
def InvP (x : Ram) : Prop := InvQ x ∧ BufP x

theorem mem_bufCells {a : UInt16} (h1 : 0x300 ≤ a.toNat) (h2 : a.toNat ≤ 0x37F) : a ∈ bufCells := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨a.toNat - 0x300, List.mem_range.mpr (by omega), ?_⟩)
  rw [show 0x300 + (a.toNat - 0x300) = a.toNat by omega]; exact UInt16.ofNat_toNat

/-- Buffer 2 with `lim2 ≤ $3C` reads only `$0340`-`$037F` (the argument of `buf2_keep_lo`). -/
theorem buf2_keep_7F {lim2 : Nat} {x y : Ram} (hl : lim2 ≤ 0x3C)
    (h : ∀ a : UInt16, 0x340 ≤ a.toNat → a.toNat ≤ 0x37F → y a = x a) (hx : Buf2 lim2 x) : Buf2 lim2 y := by
  obtain ⟨n, ch, hle, h40⟩ := hx
  have e : y 0x340 = x 0x340 := h _ (by decide) (by decide)
  refine ⟨n, Reader.chain_congr ch (fun j _ hj => ?_), hle, by rw [e]; exact h40⟩
  have hn : ((0x341 : UInt16) + j.toUInt16).toNat = 0x341 + j := by simp [UInt16.toNat_add]; omega
  exact h _ (by rw [hn]; omega) (by rw [hn]; omega)

/-- `BufP` depends only on `bufCells`. -/
theorem bufP_congr {x y : Ram} (h : ∀ c ∈ bufCells, y c = x c) (hx : BufP x) : BufP y := by
  refine ⟨⟨Reader.buf1_keep_lo (by decide) (fun a h1 h2 => h a (mem_bufCells h1 (by omega))) hx.1.1,
    buf2_keep_7F (by decide) (fun a h1 h2 => h a (mem_bufCells (by omega) h2)) hx.1.2⟩, ?_⟩
  rw [Sel, h 0x773 (List.mem_append_right _ (List.mem_singleton_self _))]; exact hx.2

/-- No cell of `bufCells` is `Junk`, all are below `$800`. -/
theorem bufCells_ok : (bufCells.all fun c => !junkB c && decide (c < 0x800)) = true := by native_decide

theorem bufCell_facts {c : UInt16} (hc : c ∈ bufCells) : ¬ Junk c ∧ c < 0x800 := by
  have := List.all_eq_true.mp bufCells_ok c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  exact ⟨not_junk this.1, this.2⟩

/-- `InvP` gives the entry predicate of `handler_run`. -/
theorem e0_of : ∀ x, InvP x → E₀ 52 33 x := fun _ hx => ⟨hx.2.1, hx.2.2, hx.1.2⟩

theorem bufE₀ : ∀ y, E₀ 52 33 y → BufP y := fun _ h => ⟨h.1, h.2.1⟩
theorem bufE₁ : ∀ y, E₁ 52 33 y → BufP y := fun _ h => ⟨h.1, by
  rcases h.2.2.2.2 with h' | h'
  · exact Or.inl h'.1
  · exact Or.inr h'.1⟩
theorem bufE₂ : ∀ y, E₂ 52 33 y → BufP y := fun _ h => h

/-! ## Transport from `InvQ` -/

/-- A model function that leaves `bufCells` alone keeps `BufP`. -/
theorem fnKeeps_B {f : Ram → Ram} (hK : FnKeeps InvQ f) (hb : ∀ x, ∀ c ∈ bufCells, f x c = x c) :
    FnKeeps InvP f :=
  fun x y hx hag => ⟨hK x y hx.1 hag, bufP_congr (fun c hc => by
    rw [hag c (bufCell_facts hc).1, hb x c hc]) hx.2⟩

/-- `f` changes only cells with `p`, and no cell of `bufCells` has `p` (checked). -/
theorem fnBuf_of {f : Ram → Ram} {p : UInt16 → Bool} (hk : ∀ x i, p i = false → f x i = x i)
    (hd : (bufCells.all fun c => !p c) = true) : ∀ x, ∀ c ∈ bufCells, f x c = x c :=
  fun x c hc => hk x c (by simpa using List.all_eq_true.mp hd c hc)

/-- A leaf writes no cell of `bufCells` (footprint and stack area). -/
def bufOutB (L : Spec) : Bool := bufCells.all fun c => !L.F c && !stackB L.s (L.depth + 2) c

theorem bufAg_leaf {L : Spec} (hb : bufOutB L = true) {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) :
    ∀ c ∈ bufCells, y c = x c := fun c hc => by
  have h := List.all_eq_true.mp hb c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact hfr c (bufCell_facts hc).2 h.1 (notStack h.2)

theorem pre_B {L : Spec} (h : LeafPre InvQ L) : LeafPre InvP L := fun x hx => h x hx.1

theorem pre2_B {I : Ram → Prop} {L : Spec} (h : LeafPre (fun x => InvQ x ∧ I x) L) :
    LeafPre (fun x => InvP x ∧ I x) L := fun x hx => h x ⟨hx.1.1, hx.2⟩

theorem keeps_B {L : Spec} (h : LeafKeeps InvQ L) (hb : bufOutB L = true) : LeafKeeps InvP L :=
  fun x y hx hq hfr => ⟨h x y hx.1 hq hfr, bufP_congr (bufAg_leaf hb hfr) hx.2⟩

theorem keeps2_B {I : Ram → Prop} {L : Spec} (h : LeafKeeps2 (fun x => InvQ x ∧ I x) InvQ L)
    (hb : bufOutB L = true) : LeafKeeps2 (fun x => InvP x ∧ I x) InvP L :=
  fun x y hx hq hfr => ⟨h x y ⟨hx.1.1, hx.2⟩ hq hfr, bufP_congr (bufAg_leaf hb hfr) hx.1.2⟩

/-- A post predicate that carries the buffers gives `InvP` from `InvQ`. -/
theorem upE {E' : Ram → Prop} (hE : ∀ y, E' y → BufP y) {y : Ram} (h : InvQ y ∧ E' y) : InvP y ∧ E' y :=
  ⟨⟨h.1, hE y h.2⟩, h.2⟩

theorem keepsE_B {E E' : Ram → Prop} {L : Spec}
    (h : LeafKeeps2 (fun x => InvQ x ∧ E x) (fun x => InvQ x ∧ E' x) L) (hE : ∀ y, E' y → BufP y) :
    LeafKeeps2 (fun x => InvP x ∧ E x) (fun x => InvP x ∧ E' x) L :=
  fun x y hx hq hfr => upE hE (h x y ⟨hx.1.1, hx.2⟩ hq hfr)

/-! ## The frame checks -/

theorem bufOut_inv : invSpecs.all bufOutB = true := by native_decide

def bufLeaves : List Spec :=
  [spec_offs1, spec_offs2, spec_spr1, spec_joypads, spec_gtIdle, spec_sprT0, spec_sprT1, spec_engPre,
   spec_engSkip]

theorem bufOut_leaves : bufLeaves.all bufOutB = true := by native_decide

theorem bufOut_of {L : Spec} (h : L ∈ bufLeaves := by simp [bufLeaves]) : bufOutB L = true :=
  List.all_eq_true.mp bufOut_leaves L h

theorem keepsB_idx (i : Nat) (hi : i < invSpecs.length) : LeafKeeps InvP invSpecs[i] :=
  keeps_B (keepsP_idx i hi) (List.all_eq_true.mp bufOut_inv _ (List.getElem_mem hi))

/-- The model functions: what each may change, against `bufCells`. -/
theorem buf_fns : (bufCells.all fun c => c != 0x789 && !ogW.contains c && !(junkB c || scW.contains c) &&
    !(c == 0x6FC || c == 0x0A || c == 0x0B || c == 0x0C) && !(c == 0x499 || c == 0x45) && c != 0x3C4 &&
    !(c == 0x3B8 || c == 0x3AD) && !msW.contains c && !airW.contains c &&
    !(c == 0x776 || c == 0x777 || c == 0xFA || c == 0x1FB || c == 0x1FC) && !tmW c && !gfxW.contains c &&
    !Gfx.GfxOut c) = true := by native_decide

theorem buf_fn {p : UInt16 → Bool} (hp : ∀ c, c ∈ bufCells → p c = false) : (bufCells.all fun c => !p c) = true :=
  List.all_eq_true.mpr fun c hc => by simp [hp c hc]

theorem bf (c : UInt16) (hc : c ∈ bufCells) :
    (c != 0x789 && !ogW.contains c && !(junkB c || scW.contains c) &&
    !(c == 0x6FC || c == 0x0A || c == 0x0B || c == 0x0C) && !(c == 0x499 || c == 0x45) && c != 0x3C4 &&
    !(c == 0x3B8 || c == 0x3AD) && !msW.contains c && !airW.contains c &&
    !(c == 0x776 || c == 0x777 || c == 0xFA || c == 0x1FB || c == 0x1FC) && !tmW c && !gfxW.contains c &&
    !Gfx.GfxOut c) = true := List.all_eq_true.mp buf_fns c hc

theorem buf_set789 : ∀ x, ∀ c ∈ bufCells, (fun r : Ram => r.set 0x789 0x18) x c = x c :=
  fnBuf_of (p := fun i => i == 0x789) (fun x i h => Ram.set_ne _ _ (by simpa using h))
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_ground : ∀ x, ∀ c ∈ bufCells, onGroundApply x c = x c :=
  fnBuf_of (p := ogW.contains) (fun x i h => onGroundApply_keep x i h)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_scroll : ∀ x, ∀ c ∈ bufCells, scrollApply x c = x c :=
  fnBuf_of (p := fun i => junkB i || scW.contains i)
    (fun x i h => by simp only [Bool.or_eq_false_iff] at h; exact scrollApply_keep x i h.1 h.2)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_ctrlIn : ∀ x, ∀ c ∈ bufCells, ctrlInApply x c = x c :=
  fnBuf_of (p := fun i => i == 0x6FC || i == 0x0A || i == 0x0B || i == 0x0C)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      obtain ⟨⟨⟨a1, a2⟩, a4⟩, a3⟩ := h
      simp only [ctrlInApply, a1, a2, a3, a4, Bool.cond_false, Bool.cond_self])
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_ctrl2 : ∀ x, ∀ c ∈ bufCells, ctrl2Apply x c = x c :=
  fnBuf_of (p := fun i => i == 0x499 || i == 0x45)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      simp only [ctrl2Apply, h.1, h.2, Bool.false_and, Bool.cond_false])
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_hole : ∀ x, ∀ c ∈ bufCells, holeApply x c = x c :=
  fnBuf_of (p := fun i => i == 0x3C4)
    (fun x i h => by simp only [holeApply, h, Bool.false_and, Bool.cond_false])
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_rel : ∀ x, ∀ c ∈ bufCells, relApply x c = x c :=
  fnBuf_of (p := fun i => i == 0x3B8 || i == 0x3AD)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      simp only [relApply, h.1, h.2, Bool.cond_false])
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_msPre : ∀ x, ∀ c ∈ bufCells, msPreApply x c = x c :=
  fnBuf_of (p := msW.contains) (fun x i h => msPreApply_keep x i h)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_jumpSwim : ∀ x, ∀ c ∈ bufCells, jumpSwimApply x c = x c :=
  fnBuf_of (p := airW.contains) (fun x i h => jumpSwim_keep x i h)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_falling : ∀ x, ∀ c ∈ bufCells, fallingApply x c = x c :=
  fnBuf_of (p := airW.contains) (fun x i h => falling_keep x i h)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_pause : ∀ x, ∀ c ∈ bufCells, pauseSt x c = x c :=
  fnBuf_of (p := fun i => i == 0x776 || i == 0x777 || i == 0xFA || i == 0x1FB || i == 0x1FC)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
      simp only [pauseSt, a4, a5, Bool.cond_false]
      exact pauseApply_out (by simpa using a1) (by simpa using a2) (by simpa using a3) x)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

theorem buf_timers : ∀ x, ∀ c ∈ bufCells, timersApply x c = x c :=
  fnBuf_of (p := tmW) (fun x i h => timersApply_out x i h)
    (buf_fn fun c hc => by have := bf c hc; simp_all)

/-! ## Pieces with their own form -/

/-- `InvQ` gives `PlayerBGCollision`'s invariant cells (`spec_bgcInv`, the last spec of `InvS`). -/
theorem invQ_bgc : ∀ x, InvQ x → Bgc.BgcInv x := fun x hx c hc => by
  obtain ⟨cs, hcs, h⟩ : spec_bgcInv.P x := hx.1 12 (by decide)
  have e : cs = [] := by simpa [spec_bgcInv, Spec.alts] using hcs
  subst e
  exact h c (by simpa [spec_bgcInv, Bgc.invCells] using hc)

/-- `InvQ` gives the handler's entry cells (`spec_gfxInv`): `$6E4` = 4, `$711` = 0. -/
theorem invQ_gfx : ∀ x, InvQ x → x 0x6E4 = 4 ∧ x 0x711 = 0 := fun x hx => by
  obtain ⟨cs, hcs, h⟩ : spec_gfxInv.P x := hx.1 13 (by decide)
  have e : cs = [] := by simpa [spec_gfxInv, Spec.alts] using hcs
  subst e
  have h1 := h (0x6E4, .set [4]) (by simp [spec_gfxInv])
  have h2 := h (0x711, .set [0]) (by simp [spec_gfxInv])
  exact ⟨by simpa [Abs.VS.mem] using h1, by simpa [Abs.VS.mem] using h2⟩

/-- No cell of `InvS` is in the handler's footprint. -/
theorem invS_cells_gfx : (invSpecs.all fun L => L.cells.all fun c =>
    decide (c < 0x800) && !Gfx.GfxOut c && !gfxW.contains c) = true := by native_decide

theorem keepsQ_gfx : Gfx.GfxKeeps InvQ := by
  intro x y hx hag
  refine ⟨fun j hj => invSpecs[j].P_congr (fun c hc => ?_) (hx.1 j hj), ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_gfx _ (List.getElem_mem hj)) c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [hag c this.1.1 this.1.2, gfxApply_keep _ this.2]
  · rw [hag 0x778 (by decide) (by decide), gfxApply_keep _ (by decide)]; exact hx.2

theorem keepsB_gfx : Gfx.GfxKeeps InvP := fun x y hx hag =>
  ⟨keepsQ_gfx x y hx.1 hag, bufP_congr (fun c hc => by
    have := bf c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hag c (bufCell_facts hc).2 this.2, gfxApply_keep _ this.1.2]) hx.2⟩

/-- `PlayerBGCollision` on the covered paths (`bgcApply`): no `InvS` cell, nor `$778`, nor a `bufCells` cell, is in
`bgcW` (which has `$484`) or `bgcOut`. So no clause of `InvP` reads a cell `bgcApply` can touch. -/
theorem invS_cells_bgc : (invSpecs.all fun L => L.cells.all fun c =>
    !Bgc.bgcOut c && !bgcW.contains c) = true := by native_decide
theorem buf_cells_bgc : (bufCells.all fun c => !Bgc.bgcOut c && !bgcW.contains c) = true := by native_decide

theorem keepsQ_bgc : ∀ x y, InvQ x → (∀ i, Bgc.bgcOut i = false → y i = bgcApply x i) → InvQ y := by
  intro x y hx hag
  refine ⟨fun j hj => invSpecs[j].P_congr (fun c hc => ?_) (hx.1 j hj), ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_bgc _ (List.getElem_mem hj)) c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hag c this.1, bgcApply_keep _ this.2]
  · rw [hag 0x778 (by decide), bgcApply_keep _ (by decide)]; exact hx.2

theorem keepsP_bgc : Bgc.BgcKeeps InvP := fun x y hx _ hag =>
  ⟨keepsQ_bgc x y hx.1 hag, bufP_congr (fun c hc => by
    have := List.all_eq_true.mp buf_cells_bgc c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hag c this.1, bgcApply_keep _ this.2]) hx.2⟩

/-- `FlagpoleRoutine` with the flag, off the score path (`flag_stage`): it changes only `FgOut` and `flagNS`
(`flagApply_ns_keep`); no `InvS` cell, nor `$778`, nor a `bufCells` cell, is in either. -/
def flagNS (c : UInt16) : Bool := c == 0x08 || c == 0x41C || c == 0xD4 || c == 0x10E || c == 0x10D

theorem invS_cells_flag : (invSpecs.all fun L => L.cells.all fun c =>
    decide (c < 0x800) && !Flag.FgOut c && !flagNS c) = true := by native_decide
theorem buf_cells_flag : (bufCells.all fun c => decide (c < 0x800) && !Flag.FgOut c && !flagNS c) = true := by
  native_decide

theorem flag_keep {x : Ram} (hns : (flagSliding x && flagDone x) = false) {c : UInt16} (h : flagNS c = false) :
    flagApply x c = x c :=
  Flag.flagApply_ns_keep x hns c (by rintro rfl; exact absurd h (by decide)) (by rintro rfl; exact absurd h (by decide))
    (by rintro rfl; exact absurd h (by decide)) (by rintro rfl; exact absurd h (by decide))
    (by rintro rfl; exact absurd h (by decide))

theorem keepsP_flag : Flag.FlagKeeps InvP := by
  intro x y hx _ hns hag
  refine ⟨⟨fun j hj => invSpecs[j].P_congr (fun c hc => ?_) (hx.1.1 j hj), ?_⟩, bufP_congr (fun c hc => ?_) hx.2⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_flag _ (List.getElem_mem hj)) c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [hag c this.1.1 this.1.2, flag_keep hns this.2]
  · rw [hag 0x778 (by decide) (by decide), flag_keep hns (by decide)]; exact hx.1.2
  · have := List.all_eq_true.mp buf_cells_flag c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [hag c this.1.1 this.1.2, flag_keep hns this.2]

/-- Every `shuffle` row has `$6EA` ∈ {`$28`, `$70`, `$A8`} (the graphics tail's entry fact). -/
theorem shuf_6EAB : (spec_shufInv.alts.all fun cs => cs.any fun c => c.1 == 0x6EA &&
    (List.range 256).all fun n => !c.2.mem n.toUInt8 || n == 0x28 || n == 0x70 || n == 0xA8) = true := by
  native_decide

theorem shuf_6EA {x : Ram} (h : spec_shufInv.P x) : x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8 := by
  obtain ⟨cs, hcs, hall⟩ := h
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp shuf_6EAB cs hcs)
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hm := hall c (List.mem_append_right _ hc)
  rw [hb.1] at hm
  have e := List.all_eq_true.mp hb.2 (x 0x6EA).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x 0x6EA).toNat.toUInt8 = x 0x6EA := UInt8.ofNat_toNat
  rw [ex, hm] at e
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with (e | e) | e
  · exact Or.inl (UInt8.toNat_inj.mp (by simpa using e))
  · exact Or.inr (Or.inl (UInt8.toNat_inj.mp (by simpa using e)))
  · exact Or.inr (Or.inr (UInt8.toNat_inj.mp (by simpa using e)))

/-- No flag in slot 5: `spec_flagpole` (footprint `$08`) writes no `InvS` cell, `$778` or `bufCells` cell. -/
theorem disj_flagpole : (invSpecs.all fun L' => disjB spec_flagpole L') = true ∧ bufOutB spec_flagpole = true := by
  native_decide

theorem keepsP_flagpole : LeafKeeps InvP spec_flagpole :=
  keeps_B (keeps_P (invS_keeps_disj _ disj_flagpole.1) out778_of) disj_flagpole.2

/-- `ColorRotation`'s keeps obligation (`stSegC_colorRot`): its frame `crF` avoids `InvS`'s cells, `$778`
and the selector; `Committed` comes from `committed_cr`. -/
theorem invS_cells_cr : (invSpecs.all fun L => L.cells.all fun c =>
    decide (c < 0x800) && !Reader.crF c) = true := by native_decide

theorem kCR_P : ∀ x y, InvP x → Committed 52 33 y →
    (∀ a : UInt16, a < 0x800 → Reader.crF a = false → y a = x a) → InvP y := by
  intro x y hx hc hfr
  refine ⟨⟨fun j hj => invSpecs[j].P_congr (fun c hc' => ?_) (hx.1.1 j hj), ?_⟩, hc, ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_cr _ (List.getElem_mem hj)) c hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact hfr c this.1 this.2
  · rw [hfr 0x778 (by decide) (by decide)]; exact hx.1.2
  · rw [Sel, hfr 0x773 (by decide) (by decide)]; exact hx.2.2

/-- `RunGameTimer`'s tick (`Reader.stSegC_gameTimer`): its frame `gtF` avoids every `InvS` cell but `$FC`
(`spec_sound`, index 11; the tick may set the hurry-up tune `$40`, in its set) and `$137`/`$138` (`spec_timerInv`,
index 14; the tick leaves them 0). -/
theorem invS_cells_gt : ((List.range invSpecs.length).all fun j => j == 11 || j == 14 ||
    (invSpecs[j]!.cells.all fun c => decide (c < 0x800) && !Reader.gtF c)) = true := by native_decide
theorem sound_cells_gt : (spec_sound.cells.all fun c => c == 0xFC || (decide (c < 0x800) && !Reader.gtF c)) = true := by
  native_decide
theorem sound_40 : ((spec_sound.pre ++ spec_sound.alts.flatten).all fun c => c.1 != 0xFC || c.2.mem 0x40) = true := by
  native_decide

theorem pGT_P : ∀ x, InvP x → Committed 52 33 x ∧ x 0x137 = 0 ∧ x 0x138 = 0 := by
  intro x hx
  obtain ⟨cs, hcs, h⟩ : spec_timerInv.P x := hx.1.1 14 (by decide)
  have e : cs = [] := by simpa [spec_timerInv, Spec.alts] using hcs
  subst e
  exact ⟨hx.2.1, mem_set1.mp (h (0x137, .set [0]) (by simp [spec_timerInv])),
    mem_set1.mp (h (0x138, .set [0]) (by simp [spec_timerInv]))⟩

theorem kGT_P : ∀ x y, InvP x → Committed 52 33 y →
    (∀ a : UInt16, a < 0x800 → Reader.gtF a = false → y a = x a) → (y 0xFC = x 0xFC ∨ y 0xFC = 0x40) →
    y 0x137 = 0 → y 0x138 = 0 → InvP y := by
  intro x y hx hc hfr hfc h7 h8
  refine ⟨⟨fun j hj => ?_, ?_⟩, hc, ?_⟩
  · by_cases e14 : j = 14
    · subst e14
      show spec_timerInv.P y
      refine ⟨[], by simp [Spec.alts, spec_timerInv], fun c hc => ?_⟩
      simp only [spec_timerInv, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact mem_set1.mpr h7
      · exact mem_set1.mpr h8
    by_cases e11 : j = 11
    · subst e11
      show spec_sound.P y
      have hs : spec_sound.P x := hx.1.1 11 hj
      have ho : ∀ c ∈ spec_sound.cells, c ≠ 0xFC → y c = x c := fun c hc hne => by
        have := List.all_eq_true.mp sound_cells_gt c hc
        have h2 : (decide (c < 0x800) && !Reader.gtF c) = true := by
          revert this; cases (decide (c < 0x800) && !Reader.gtF c) <;> simp [hne]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
        exact hfr c h2.1 h2.2
      rcases hfc with e | e
      · exact spec_sound.P_congr (fun c hc => by
          by_cases hne : c = 0xFC
          · subst hne; exact e
          · exact ho c hc hne) hs
      · obtain ⟨cs, hcs, hall⟩ := hs
        refine ⟨cs, hcs, fun c hc => ?_⟩
        have hm : c ∈ spec_sound.pre ++ spec_sound.alts.flatten := by
          rcases List.mem_append.mp hc with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · exact List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨cs, hcs, h⟩))
        by_cases hne : c.1 = 0xFC
        · rw [hne, e]
          have := List.all_eq_true.mp sound_40 c hm
          simpa [hne] using this
        · have hc' : c.1 ∈ spec_sound.cells := by
            simp only [Spec.cells, List.mem_map]; exact ⟨c, hm, rfl⟩
          rw [ho _ hc' hne]; exact hall c hc
    · have hd := List.all_eq_true.mp invS_cells_gt j (List.mem_range.mpr hj)
      simp only [Bool.or_eq_true, beq_iff_eq, e11, e14, false_or] at hd
      rw [getElem!_pos invSpecs j hj] at hd
      refine invSpecs[j].P_congr (fun c hc' => ?_) (hx.1.1 j hj)
      have := List.all_eq_true.mp hd c hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact hfr c this.1 this.2
  · rw [hfr 0x778 (by decide) (by decide)]; exact hx.1.2
  · rw [Sel, hfr 0x773 (by decide) (by decide)]; exact hx.2.2

/-! ## The facts -/

/-- The flag's score path (`flag_score_stage`): the clauses of `InvS` read no cell it writes but the digit
modifiers `$137`/`$138` (`spec_timerInv`), which are 0 before (the clause) and after (`EraseDMods`). -/
theorem invS_cells_score : (invSpecs.all fun L => L.cells.all fun c => decide (c < 0x800) && !Flag.FgOut c &&
    (c == 0x137 || c == 0x138 || (!Flag.FsOut c && !Flag.fsW c))) = true := by native_decide

theorem keepsP_score : Flag.FlagScoreKeeps InvP 52 33 := by
  intro x z y hx _ _ _ hcz hzx h7 h8 _ _ hyz
  have g7 : x 0x137 = 0 := (pGT_P x hx).2.1
  have g8 : x 0x138 = 0 := (pGT_P x hx).2.2
  have yx : ∀ c, c < 0x800 → Flag.FgOut c = false →
      (c = 0x137 ∨ c = 0x138 ∨ (Flag.FsOut c = false ∧ Flag.fsW c = false)) → y c = x c := by
    intro c hc hg h
    rw [hyz c hc hg]
    rcases h with rfl | rfl | ⟨a, b⟩
    · rw [h7, g7]
    · rw [h8, g8]
    · exact hzx c hc a b
  refine ⟨⟨fun j hj => invSpecs[j].P_congr (fun c hc => ?_) (hx.1.1 j hj), ?_⟩, ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_score _ (List.getElem_mem hj)) c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine yx c h1 h2 ?_
    rcases h3 with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rw [yx 0x778 (by decide) (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩))]; exact hx.1.2
  · have bz : BufP z := ⟨hcz, by
      have := hx.2.2
      unfold Sel at this ⊢
      rw [hzx 0x773 (by decide) (by decide) (by decide)]; exact this⟩
    exact bufP_congr (fun c hc => by
      have := List.all_eq_true.mp buf_cells_flag c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact hyz c this.1.1 this.1.2) bz

/-! ## The in-play prefix (`coreApply`, G2) -/

theorem keepsP_core : FnKeeps InvQ coreApply := fnKeeps_P' keeps_core fun x => by simp [coreApply]

theorem keepsP_engIdle : FnKeeps InvQ engIdleApply := fnKeeps_P' keeps_engIdle fun x => by simp [engIdleApply]

theorem buf_engIdle : ∀ x, ∀ c ∈ bufCells, engIdleApply x c = x c :=
  fnBuf_of (p := fun i => i == 0x0C || i == 0x0D)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      simp only [engIdleApply, h.1, h.2, Bool.cond_false])
    (by native_decide)

theorem buf_core : ∀ x, ∀ c ∈ bufCells, coreApply x c = x c :=
  fnBuf_of (p := fun i => i == 0x6FC || i == 0x1FA || i == 0x1FB)
    (fun x i h => by
      simp only [Bool.or_eq_false_iff] at h
      obtain ⟨⟨a1, a2⟩, a3⟩ := h
      simp only [coreApply, a1, a2, a3, Bool.cond_false])
    (by native_decide)

/-- `spec_bgcInv` (index 12): one or two players. -/
theorem invP_753 (x : Ram) (hx : InvP x) : x 0x753 ≤ 1 := by
  have h := hx.1.1 12 (by decide)
  have e : invSpecs[12]'(by decide) = spec_bgcInv := rfl
  rw [e] at h
  obtain ⟨cs, -, hall⟩ := h
  have := hall (0x753, .set [0, 1]) (List.mem_append_left _ (by simp [spec_bgcInv]))
  revert this; generalize x 0x753 = v; revert v
  exact (by intro v hv; simp [Smb.Abs.VS.mem] at hv; bv_decide : ∀ v : UInt8, (Smb.Abs.VS.set [0, 1]).mem v = true → v ≤ 1)

theorem facts_spike : Facts InvP (E₀ 52 33) (E₁ 52 33) (E₂ 52 33) 52 33 where
  kDisp := fnKeeps_B keepsP_set789 buf_set789
  kGround := fnKeeps_B keepsP_ground buf_ground
  kScroll := fnKeeps_B keepsP_scroll buf_scroll
  kId := fnKeeps_B keepsP_id fun _ _ _ => rfl
  kCtrlIn := fnKeeps_B keepsP_ctrlIn buf_ctrlIn
  kCore := fnKeeps_B keepsP_core buf_core
  kEngIdle := fnKeeps_B keepsP_engIdle buf_engIdle
  i753 := invP_753
  kCtrl2 := fnKeeps_B keepsP_ctrl2 buf_ctrl2
  kHole := fnKeeps_B keepsP_hole buf_hole
  kRel := fnKeeps_B keepsP_rel buf_rel
  kMsPre := fnKeeps_B keepsP_msPre buf_msPre
  kJumpSwim := fnKeeps_B keepsP_jumpSwim buf_jumpSwim
  kFalling := fnKeeps_B keepsP_falling buf_falling
  pInitScroll := pre2_B (pre_PE pre_initScroll)
  kInitScroll := keepsE_B (keeps_PE (keeps_initScroll (by decide) (by decide)) out778_of) bufE₀
  sel0 := fun _ h => h.2.1
  sel2 := fun _ h => h.2
  pUS := fun _ h => h.2
  kUS := fun x y hx hq hfr => upE bufE₂ (kUS x y ⟨hx.1.1, hx.2⟩ hq hfr)
  pTopScore := pre_B (pre_P (invS_pre_idx 9 (by decide)))
  kTopScore := keepsB_idx 9 (by decide)
  pFireball := pre_B (pre_P (invS_pre_idx 0 (by decide)))
  kFireball := keepsB_idx 0 (by decide)
  pBlockMT := pre_B (pre_P (invS_pre_idx 1 (by decide)))
  kBlockMT := keepsB_idx 1 (by decide)
  pBlockObjs := pre_B (pre_P (invS_pre_idx 2 (by decide)))
  kBlockObjs := keepsB_idx 2 (by decide)
  pMisc := pre_B (pre_P (invS_pre_idx 3 (by decide)))
  kMisc := keepsB_idx 3 (by decide)
  pCannons := pre_B (pre_P (invS_pre_idx 4 (by decide)))
  kCannons := keepsB_idx 4 (by decide)
  pWhirl := pre_B (pre_P (invS_pre_idx 5 (by decide)))
  kWhirl := keepsB_idx 5 (by decide)
  kFlagpole := fun x y hx hq hfr => keepsP_flagpole x y hx.1 hq hfr
  kFlag := keepsP_flag
  kScore := keepsP_score
  p6EA := fun x hx => shuf_6EA (by have h := hx.1.1 16 (by decide); rwa [shuf_idx] at h)
  bCR := by decide
  pCR := fun _ hx => hx.2.1
  pGT := pGT_P
  kGT := kGT_P
  kCR := kCR_P
  pBbox := pre_B (pre_P (invS_pre_idx 7 (by decide)))
  kBbox := keepsB_idx 7 (by decide)
  pStarPal := pre_B (pre_P (invS_pre_idx 8 (by decide)))
  kStarPal := keepsB_idx 8 (by decide)
  pSh1 := pre2_B (pre_PE pre_sh1)
  kSh1 := keepsE_B (keepsP_sh1 (by decide) (by decide)) bufE₀
  pSh2a := fun x h => pre_PE pre_sh2a x ⟨h.1.1.1, h.1.2, h.2⟩
  kSh2a := fun x y h hq hfr =>
    upE bufE₁ (keeps_PE (keeps_sh2a (by decide) (by decide)) out778_of x y ⟨h.1.1.1, h.1.2, h.2⟩ hq hfr)
  pSh2b := fun x h => pre_PE pre_sh2b x ⟨h.1.1.1, h.1.2, h.2⟩
  kSh2b := fun x y h hq hfr =>
    upE bufE₁ (keeps_PE (keeps_sh2b (by decide) (by decide)) out778_of x y ⟨h.1.1.1, h.1.2, h.2⟩ hq hfr)
  pSh3a := fun x h => pre_PE pre_sh3a x ⟨h.1.1.1, h.1.2, h.2⟩
  kSh3a := fun x y h hq hfr =>
    upE bufE₂ (keeps_PE (keeps_sh3a (by decide) (by decide)) out778_of x y ⟨h.1.1.1, h.1.2, h.2⟩ hq hfr)
  pSh3b := fun x h => pre_PE pre_sh3b x ⟨h.1.1.1, h.1.2, h.2⟩
  kSh3b := fun x y h hq hfr =>
    upE bufE₂ (keeps_PE (keeps_sh3b (by decide) (by decide)) out778_of x y ⟨h.1.1.1, h.1.2, h.2⟩ hq hfr)
  pOffs1 := pre_B (pre_P pre_offs1)
  kOffs1 := keeps_B (keeps_P keeps_offs1 out778_of) bufOut_of
  pOffs2 := pre_B (pre_P pre_offs2)
  kOffs2 := keeps_B (keeps_P keeps_offs2 out778_of) bufOut_of
  pSpr1 := pre_B (pre_P pre_spr1)
  kSpr1 := keeps_B (keeps_P keeps_spr1 out778_of) bufOut_of
  pSprT0 := pre2_B preP_sprT0
  kSprT0 := keeps2_B keepsP_sprT0 bufOut_of
  pSprT1 := pre2_B preP_sprT1
  kSprT1 := keeps2_B keepsP_sprT1 bufOut_of
  kEngPre := keeps2_B keepsP_engPre bufOut_of
  kEngSkip := keeps2_B keepsP_engSkip bufOut_of
  kPause := fnKeeps_B keepsP_pause buf_pause
  kTimers := fnKeeps_B keepsP_timers buf_timers
  kGtIdle := keeps2_B keepsP_gtIdle bufOut_of
  kJoy := keeps_B keepsP_joy bufOut_of
  pSound := pre_B (pre_P (invS_pre_idx 11 (by decide)))
  kSound := keepsB_idx 11 (by decide)
  pBgc := fun x hx => invQ_bgc x hx.1
  kBgc := keepsP_bgc
  pGfx := fun x hx => invQ_gfx x hx.1
  kGfx := keepsB_gfx

/-! ## The run -/

/-- **The spike's handler run, inductive in the upload buffer**: from any entry with `InvP` (which includes
`Committed 52 33` and the selector) to `InvP` at `$8178`, given only the open segments. -/
theorem spike_run_11 {E : Type} {G : Fns0O E} (O : SegsO (fun _ => InvP) (E₀ 52 33) (E₁ 52 33) G) (e : E)
    (r₀ : Ram) :
    RunC (Stage InvP r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStep G.full j₁ j₂ e r₀, Stage InvP o.1 0x8178 0xFB c) := by
  intro δ _ t hp
  exact handler_run (Inv := fun _ => InvP) (fun _ => facts_spike) O e r₀ δ t
    ⟨hp.here, hp.agree, ⟨hp.inv, e0_of _ hp.inv⟩, hp.frm⟩

/-- `InvP` gives `Committed 52 33` and the selector. -/
theorem invP_buf : ∀ x, InvP x → Committed 52 33 x ∧ Sel x := fun _ hx => hx.2

/-- **`InvP` is satisfiable**, with empty buffers. -/
theorem invP_sat : ∃ x, InvP x :=
  let ⟨x, h1, h2⟩ := invS_sat; ⟨x, ⟨h1, h2.2.2⟩, h2.1, h2.2.1⟩

/-- **And with a record queued in buffer 1** (a palette record, offset 7). -/
theorem invP_sat_rec : ∃ x, InvP x ∧ x 0x300 = 7 ∧ x 0x301 ≠ 0 :=
  let ⟨x, h1, h2, h3⟩ := invS_sat_rec; ⟨x, ⟨⟨h1, h2.2.2⟩, h2.1, h2.2.1⟩, h3⟩

/-- **The timer ticks without running out** under `InvP`: `satW` with `OperMode` 1, `$0E` = 8, `$B5` = 1, clock 400
(`$137 = $138 = 0` as in `satW`). -/
def satT (x : UInt16) : UInt8 :=
  if x = 0x770 then 1 else if x = 0x0E then 8 else if x = 0xB5 then 1 else if x = 0x7F8 then 4 else satW x

theorem satT_checks : (invSpecs.all fun L => L.Pb satT) = true ∧ Smb.Committed.committedB 52 33 satT = true := by
  native_decide

theorem invP_sat_tick : ∃ x, InvP x ∧ ¬ gtIdle x ∧ ¬ clockZero x :=
  ⟨satT, ⟨⟨invS_of_Pb satT_checks.1, by decide⟩, Smb.Committed.committed_of_B satT_checks.2, Or.inl (by decide)⟩,
    by decide, by decide⟩

end Smb.Sim.Spike

import Smb.Level.Play.Area
import Smb.Level.Ins

/-!
# The cuts of a gameplay frame

`scrollJoint`: the screen's position and the loader's pixel count go up by the same 0 to 3. `loadJoint`: the level
loader does one of its eight tasks if it is in the middle of a pair of columns, or if the count has reached 32, which is
then taken off it.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

/-- Nothing is known or related about the cells a cut writes. -/
def Area.free (A : Area) (w : List UInt16) : Bool := w.all fun a => isTop (gAt A.G a) && A.rels.all fun r => !r.cells.contains a

theorem Area.Mem.write {A : Area} (hl : A.limitsOk = true) {w : List UInt16} (hf : A.free w = true) (hw : ∀ a ∈ K, a ∉ w) {r r' : Ram}
    (m : A.Mem r) (h : ∀ a, a ∉ w → r' a = r a) : A.Mem r' := by
  simp only [Area.free, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true] at hf
  refine ⟨(env hl).keep _ _ (fun a ha => h a (hw a ha)) m.base, fun a => ?_, fun n hn => ?_⟩
  · by_cases ha : a ∈ w
    · exact isTop_mem (hf a ha).1 _
    · rw [h a ha]; exact m.glob a
  · refine relOk_congr (fun a ha => h a fun hm => ?_) (m.rel n hn)
    have := (hf a hm).2 n hn
    rw [getElem!_pos A.rels n hn] at ha
    simp [ha] at this


/-! ## The scroll -/

def scrollJoint (A : Area) (hl : A.limitsOk = true) (hf : A.free Scroll.moved = true) : Joint A where
  cut := scrollCut
  eff := Scroll.Scrolled
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [scrollCut, Bool.and_eq_true] at hpre
    obtain ⟨hpf, hay⟩ := hpre
    have ha := hh.a
    have hy := hh.y
    have one {u w : UInt8} (h : (VS.set [u]).mem w = true) : w = u := by simpa [VS.mem] using h
    have k : c.p.regs.y = c.p.regs.a ∧ c.p.regs.a ≤ 3 := by
      revert hay ha hy
      split
      · rename_i u v e1 e2
        rw [e1, e2]
        intro h ha hy
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rw [one ha, one hy]; exact ⟨h.1.symm, h.2⟩
      · intro h; cases h
    refine (Scroll.eleven (S := A.spec) (V := V) (s := x.s) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp⟩
      (by decide) k.1 k.2 fun m hm => (f.mem.write hl hf (by decide) hm).quiet hl).mono ?_
    rintro c' ⟨a, q, m, I, h4, h3, eff⟩
    have hfl : q &&& 0x3C = 0x24 := h3.trans (mem_flags _ (VS.sub_sound hpf hh.p))
    obtain ⟨u, hu, e1, e2, other⟩ := id eff
    have m' : A.Mem c'.p.ram := by rw [I.ram]; exact f.mem.write hl hf (by decide) other
    refine ⟨⟨_, List.mem_singleton.2 rfl, ?_, I.nmi, ?_, m'⟩, by rw [I.ram]; exact eff, fun a ha => ?_⟩
    · intro i hi; rw [I.prg]; exact f.code i hi
    · refine ⟨by rw [I.regs], by rw [I.regs], rfl, by rw [I.regs]; exact hh.x, by rw [I.regs]; exact hh.y,
        by rw [I.regs]; exact flags_mem _ hfl, by rw [I.regs]; exact h4, I.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [I.ram, other d.1 ?_]
      · exact hh.cells d hd
      · intro h
        simp only [Scroll.moved, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> rw [h] at hn <;> exact absurd hn (by decide)
    · rw [I.ram]; exact other a (by revert a; decide)

/-! ## The level loader -/

/-- What one frame's visit to the loader does: nothing, or one task. A new pair of columns starts only when the pixel
count has reached 32. -/
def Loaded (fin : UInt8) (col : Nat) (r r' : Ram) : Prop :=
  (∀ a ∈ loading.held, r' a = r a) ∨
    r' 0x71A = r 0x71A ∧ r' 0x71C = r 0x71C ∧ Ticked fin col r r' ∧
      (r 0x71F ≠ 0 ∧ r' 0x73D = r 0x73D ∨ r 0x71F = 0 ∧ 0x20 ≤ r 0x73D ∧ r' 0x73D = r 0x73D - 0x20)

theorem exactly_eq {g : Global} {b : Box} {a : UInt16} {r : Ram} (h : exact g b a = true)
    (k : (known g b a).mem (r a) = true) : exactly g b a = r a := by
  revert h k
  unfold exact exactly
  cases known g b a with
  | top => intro h; cases h
  | set l => match l with
    | [] => intro h; cases h
    | [u] => intro _ k; simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at k; exact k.symm
    | _ :: _ :: _ => intro h; cases h

theorem ticked_congr {fin : UInt8} {col : Nat} {r r1 r' r1' : Ram} (h : Ticked fin col r r') (e : ∀ a ∈ tickCells, r1 a = r a) (e' : ∀ a ∈ tickCells, r1' a = r' a) :
    Ticked fin col r1 r1' := by
  simp only [Ticked, column] at h ⊢
  rw [e 0x72C (by decide), e 0x71F (by decide), e 0x725 (by decide), e 0x726 (by decide),
    e' 0x72C (by decide), e' 0x71F (by decide), e' 0x725 (by decide), e' 0x726 (by decide)]
  exact h

theorem tick_sound {fin : UInt8} {col : Nat} {g : Global} {e x : Box} {r r' : Ram} (h : tick fin col g e x = true) (he : ∀ a, (known g e a).mem (r a) = true)
    (hx : ∀ a, (known g x a).mem (r' a) = true) : Ticked fin col r r' := by
  simp only [tick, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact fun hn => absurd ((exactly_eq h1 (he _)).symm.trans h2) hn
  · exact ticked_congr h3 (fun a ha => (exactly_eq (h1 a ha) (he a)).symm) fun a ha => (exactly_eq (h2 a ha) (hx a)).symm

theorem mem_set {a : UInt16} {v : VS} {d : UInt16 × VS} : ∀ {l : Cells}, d ∈ Cells.set l a v → d = (a, v) ∨ d ∈ l
  | [], h => by simp only [Cells.set, List.mem_singleton] at h; exact .inl h
  | (j, w) :: l, h => by
    simp only [Cells.set] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · split at h
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact .inr h
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (h ▸ List.mem_cons_self)
        · exact (mem_set h).imp id (List.mem_cons_of_mem _)

/-- The joined facts of a call's box and its exit. -/
theorem merge_cells {w : ByteArray} {b x : Box} {r : Ram} (hb : ∀ d ∈ b.cells, isW w d.1 = false → d.2.mem (r d.1) = true)
    (hx : ∀ d ∈ x.cells, d.2.mem (r d.1) = true) : ∀ d ∈ (merge w b x []).cells, d.2.mem (r d.1) = true := by
  simp only [merge]
  have go : ∀ (l acc : Cells), (∀ d ∈ l, isW w d.1 = false → d.2.mem (r d.1) = true) → (∀ d ∈ acc, d.2.mem (r d.1) = true) →
      ∀ d ∈ l.foldl (fun acc c => if isW w c.1 then acc else match cellVS x.cells c.1 with
        | some v => if v.leq c.2 then acc else Cells.set acc c.1 c.2
        | none => Cells.set acc c.1 c.2) acc, d.2.mem (r d.1) = true := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons c l ih =>
      intro acc hl ha
      rw [List.foldl_cons]
      refine ih _ (fun d hd => hl d (List.mem_cons_of_mem _ hd)) ?_
      have add : isW w c.1 = false → ∀ d ∈ Cells.set acc c.1 c.2, d.2.mem (r d.1) = true := fun hw d hd => by
        rcases mem_set hd with rfl | hd
        · exact hl _ List.mem_cons_self hw
        · exact ha d hd
      by_cases hw : isW w c.1 = true
      · rw [ite_eq_left hw]; exact ha
      · rw [ite_eq_right hw]
        have hw : isW w c.1 = false := by simpa using hw
        split
        · split
          · exact ha
          · exact add hw
        · exact add hw
  exact go _ _ hb hx

/-! ### The instructions around the call -/

def loadCode : List (UInt16 × UInt8) :=
  [(0xAF6F, 0xAD), (0xAF70, 0x73), (0xAF71, 7), (0xAF72, 0xC9), (0xAF73, 6), (0xAF74, 0xF0), (0xAF75, 0x1C),
   (0xAF76, 0xAD), (0xAF77, 0x1F), (0xAF78, 7), (0xAF79, 0xD0), (0xAF7A, 0x14), (0xAF7B, 0xAD), (0xAF7C, 0x3D), (0xAF7D, 7),
   (0xAF7E, 0xC9), (0xAF7F, 0x20), (0xAF80, 0x30), (0xAF81, 0x10), (0xAF82, 0xAD), (0xAF83, 0x3D), (0xAF84, 7),
   (0xAF85, 0xE9), (0xAF86, 0x20), (0xAF87, 0x8D), (0xAF88, 0x3D), (0xAF89, 7), (0xAF8A, 0xA9), (0xAF8B, 0),
   (0xAF8C, 0x8D), (0xAF8D, 0x40), (0xAF8E, 3), (0xAF8F, 0x20), (0xAF90, 0xB0), (0xAF91, 0x92), (0x92C7, 0x60)]

theorem rom_loadCode : loadCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide

theorem load_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : loadCode.contains (a, v) = true) :
    s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_loadCode _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

/-- The loader `q` fits the cut, while the cells `cs` are within their sets. -/
def Area.loadFitsAt (A : Area) (cs : Cells) : Bool :=
  match A.ext[0]? with
  | none => false
  | some q =>
    q.entries.any (Box.le A.G { extEntry 0x92B0 0xF7 with cells := (0x340, .set [0]) :: cs }) &&
    q.exits.all (fun x => x.pc == 0x92C7 && x.s == 0xF7 && x.p.sub (.set flags)) &&
    q.aborts.isEmpty && ([0x1F8, 0x1F9, 0x71A, 0x71C, 0x73D] ++ saved ++ K).all q.prot &&
    (q.keeps ++ q.owns).all (· < A.rels.size) && (List.range A.rels.size).all (q.keeps ++ q.owns).contains &&
    A.free [0x73D, 0x1F8, 0x1F9] && cs.all fun d => ![0x73D, 0x1F8, 0x1F9].contains d.1

/-- Its page is at most `lim`. -/
def pageCells (lim : UInt8) : Cells := [(0x725, .set ((List.range (lim.toNat + 1)).map Nat.toUInt8))]

def Area.loadFits (A : Area) (lim : UInt8) : Bool := A.loadFitsAt (pageCells lim)

theorem pageCells_mem {lim : UInt8} {r : Ram} (h : r 0x725 ≤ lim) : ∀ d ∈ pageCells lim, d.2.mem (r d.1) = true := by
  intro d hd
  rw [pageCells, List.mem_singleton] at hd
  subst hd
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨(r 0x725).toNat, Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h), UInt8.ofNat_toNat⟩

/-- The loader leaves the cells `more` alone. -/
def Area.loadKeeps (A : Area) (more : List UInt16) : Bool :=
  more.all fun a => A.ext[0]!.prot a && ![0x73D, 0x1F8, 0x1F9, 0x340].contains a

theorem due {d : UInt8} (h : (d - 0x20) &&& 0x80 = 0) : 0x20 ≤ d := by bv_decide

theorem at_ok {r : Regs} {a : UInt16} (e : r.pc = a) (h : a ≠ 0x8178 ∧ a ≠ Plan.idlePC ∧ a ∉ V := by decide) :
    r.pc ≠ 0x8178 ∧ r.pc ≠ Plan.idlePC ∧ r.pc ∉ V := by rw [e]; exact h

/-- What the loader's own file proves about its routine. -/
def Area.Loads (A : Area) : Prop := ∀ c : Plan.Core, Code Slice.rom c.p → c.ctrl &&& 0x80 = 0 → A.Base c.p.ram →
  (∀ n ∈ A.ext[0]!.keeps ++ A.ext[0]!.owns, RelOk A.rels[n]! c.p.ram) →
  (∃ e ∈ A.ext[0]!.entries, Holds A.ext[0]!.prot A.G c.p.ram e c.p) →
    Thru A.spec V c fun c' => Ends A.rels A.G A.ext[0]! c.p.ram c' ∧ Ticked A.listEnd A.lastCol c.p.ram c'.p.ram

theorem Area.loads {A : Area} {hints : String} {end_ : UInt16} {sOut : UInt8} (h : A.routineOk hints end_ sOut = true) : A.Loads := by
  simp only [Area.routineOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hall⟩, _⟩, hs⟩, ht⟩ := h
  generalize A.solved hints false end_ sOut [] = sol at hall hs ht
  intro c code off base rel hold
  refine ProcSpec.effect (calls_sound (env hl) hall fun i hi => absurd hi (Nat.not_lt_zero i)) hs (f := tick A.listEnd A.lastCol A.G) ?_ tick_sound
    code off base rel hold
  intro i hi e he ⟨b, hb, epc⟩ x hx
  simp only [Array.all_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
  have k := ht i hi e (by rw [getElem!_pos sol.2 i hi] at he; exact he)
  refine k.resolve_left (fun k => ?_) x (by rw [getElem!_pos sol.2 i hi] at hx; exact hx)
  have : (A.ext[0]!.entries.any (·.pc == e.pc)) = true := by
    rw [List.any_eq_true]; exact ⟨b, hb, beq_iff_eq.2 epc.symm⟩
  rw [this] at k; cases k

open Ins Scroll in
/-- From the call at `$AF8F` to the `rts` at `$AF92`. `m` is `r`, but for the pixel count. -/
theorem Area.load_call {A : Area} (hl : A.limitsOk = true) {cs : Cells} (hf : A.loadFitsAt cs = true) (E : A.Loads)
    {more : List UInt16} (hmore : A.loadKeeps more = true) {x : Box} {c : Plan.Core}
    (hpre : (loadCut A.G A.ext[0]!).pre x = true) (f : A.Fit x c) (hlim : ∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true) {a p : UInt8} {m : Ram}
    (hm : ∀ i, i ≠ 0x73D → m i = c.p.ram i) (hp : p &&& 0x3C = 0x24)
    (hd : c.p.ram 0x71F ≠ 0 ∧ m 0x73D = c.p.ram 0x73D ∨
      c.p.ram 0x71F = 0 ∧ 0x20 ≤ c.p.ram 0x73D ∧ m 0x73D = c.p.ram 0x73D - 0x20) :
    ∀ c1, Is c.p.prg ⟨0xAF8F, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ m c1 →
      Thru A.spec V c1 fun c' => (∃ y ∈ (loadCut A.G A.ext[0]!).after x, A.Fit y c') ∧ Loaded A.listEnd A.lastCol c.p.ram c'.p.ram ∧
        (∀ a ∈ more, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  simp only [Area.loadKeeps, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hmore
  have B {a v} (h : loadCode.contains (a, v) = true) := load_byte f.code (a := a) (v := v) h
  simp only [loadCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hs, hpf⟩, _⟩, h340⟩, hlt⟩ := hpre
  have z340 : c.p.ram 0x340 = 0 := by
    simpa [has, VS.mem] using VS.sub_sound h340 (known_mem f.hold 0x340)
  unfold Area.loadFitsAt at hf
  cases hq : A.ext[0]? with
  | none => rw [hq] at hf; cases hf
  | some q =>
  have hq' : A.ext[0]! = q := by rw [getElem!_def, hq]
  rw [hq] at hf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
    List.mem_range, List.contains_eq_mem] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e, he, hle⟩, hex⟩, hab⟩, hpr⟩, hk⟩, hk'⟩, hfree⟩, hcs⟩ := hf
  unfold Area.Loads at E
  rw [hq'] at E hmore ⊢
  have irq' := irq hp
  have mm : A.Mem m := f.mem.write hl hfree (by decide) fun i hi => hm i (by rintro rfl; exact hi (by decide))
  refine one (jsr (b := 0xB0) (c := 0x92) (n := 0x92B0) (u := 0xAF) (v := 0x91) ⟨by decide, by decide, by decide⟩ irq' (B (by decide)) (B (by decide))
    (B (by decide)) (by decide) (by decide) (by decide) (by decide)) (mm.quiet hl) (at_ok (a := 0xAF8F) rfl) ?_
  intro c1 I
  -- the RAM at the loader's entry
  have r1 (i : UInt16) (h1 : i ≠ 0x1F8) (h2 : i ≠ 0x1F9) : c1.p.ram i = m i := by
    rw [I.ram]; exact (upd_other _ _ _ _ h1).trans (upd_other _ _ _ _ h2)
  have s8 : c1.p.ram 0x1F8 = 0x91 := by rw [I.ram]; exact upd_same _ _ _
  have s9 : c1.p.ram 0x1F9 = 0xAF := by rw [I.ram]; exact (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  have m1 : A.Mem c1.p.ram := mm.write hl hfree (by decide) fun i hi =>
    r1 i (by rintro rfl; exact hi (by decide)) (by rintro rfl; exact hi (by decide))
  have code1 : Code Slice.rom c1.p := fun i hi => by rw [I.prg]; exact f.code i hi
  have hold1 : Holds (fun _ => true) A.G c1.p.ram { extEntry 0x92B0 0xF7 with
      cells := (0x340, .set [0]) :: cs } c1.p := by
    refine ⟨by rw [I.regs]; rfl, by rw [I.regs]; rfl, rfl, rfl, rfl, by rw [I.regs]; exact flags_mem _ hp,
      by rw [I.regs]; exact irq', I.bad, fun d hd => ?_, m1.glob, fun _ _ => rfl⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · show (VS.set [0]).mem (c1.p.ram 0x340) = true
      rw [r1 _ (by decide) (by decide), hm _ (by decide), z340]; rfl
    · have n := hcs d hd
      have ne (i : UInt16) (hi : i ∈ ([0x73D, 0x1F8, 0x1F9] : List UInt16)) : d.1 ≠ i := by
        rintro e; rw [e] at n; revert hi n; clear e; intro n hi; simp_all
      rw [r1 _ (ne _ (by decide)) (ne _ (by decide)), hm _ (ne _ (by decide))]
      exact hlim d hd
  refine (E c1 code1 I.nmi m1.base (fun n hn => m1.rel n (hk n hn))
    ⟨e, he, { holds_le hold1 hle with frame := fun _ _ => rfl }⟩).bind ?_
  rintro c2 ⟨⟨code2, off2, _, hd2⟩, tk⟩
  rcases hd2 with ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩
  case inr => rw [hab] at hy; exact absurd hy List.not_mem_nil
  obtain ⟨⟨y1, y2⟩, y3⟩ := hex y hy
  have pr {i : UInt16} (hi : i ∈ [0x1F8, 0x1F9, 0x71A, 0x71C, 0x73D] ++ saved ++ K) : c2.p.ram i = c1.p.ram i := hh.frame i (hpr i hi)
  have b2 : A.Base c2.p.ram := (env hl).keep _ _ (fun i hi => pr (List.mem_append_right _ hi)) m1.base
  have m2 : A.Mem c2.p.ram := ⟨b2, hh.glob, fun n hn => hr n (hk' n hn)⟩
  have fl2 : c2.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound y3 hh.p)
  have is2 : Is c2.p.prg ⟨0x92C7, c2.p.regs.a, c2.p.regs.x, c2.p.regs.y, 0xF7, c2.p.regs.p⟩ c2.p.ram c2 := by
    refine ⟨?_, rfl, rfl, hh.bad, off2⟩
    have e1 := hh.pc.trans y1
    have e2 := hh.sp.trans y2
    generalize c2.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  have B2 {a v} (h : loadCode.contains (a, v) = true) := load_byte code2 (a := a) (v := v) h
  refine one (rts (s := 0xF7) (l := 0x91) (h := 0xAF) (n := 0xAF92) ⟨by decide, by decide, by decide⟩ (irq fl2) (B2 (by decide))
    (by rw [show stack (0xF7 + 1) = 0x1F8 by decide]; exact (pr (by decide)).trans s8)
    (by rw [show stack (0xF7 + 2) = 0x1F9 by decide]; exact (pr (by decide)).trans s9) (by decide) (by decide)) (m2.quiet hl) (at_ok (a := 0x92C7) rfl) ?_ c2 is2
  intro c3 J
  have all3 (i : UInt16) : c3.p.ram i = c2.p.ram i := by rw [J.ram]
  have tr {i : UInt16} (hi : i ∈ [0x1F8, 0x1F9, 0x71A, 0x71C, 0x73D] ++ saved ++ K) (h1 : i ≠ 0x1F8) (h2 : i ≠ 0x1F9) :
      c3.p.ram i = m i := (all3 i).trans ((pr hi).trans (r1 i h1 h2))
  refine Thru.done J.bad (by rw [J.ram]; exact m2.quiet hl) ⟨⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩), ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun i hi => by rw [J.prg]; exact code2 i hi, J.nmi, ?_, by rw [J.ram]; exact m2⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; rfl, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact hh.p, by rw [J.regs]; exact irq fl2, J.bad, ?_, by rw [J.ram]; exact hh.glob, fun _ _ => rfl⟩
    rw [J.ram]
    refine merge_cells (fun d hd hw => ?_) hh.cells
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    have n (i : UInt16) (hi : ([0x73D, 0x1F8, 0x1F9] : List UInt16).contains i = true) : d.1 ≠ i := by
      rintro rfl; rw [hi] at hn; exact absurd hn (by decide)
    have fr : c2.p.ram d.1 = c1.p.ram d.1 := hh.frame _ (by
      simp only [Proc.prot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hlt d hd, by simpa [isW] using hw⟩)
    rw [fr, r1 _ (n _ (by decide)) (n _ (by decide)), hm _ (n _ (by decide))]
    exact f.hold.cells d hd
  · refine Or.inr ⟨(tr (by decide) (by decide) (by decide)).trans (hm _ (by decide)),
      (tr (by decide) (by decide) (by decide)).trans (hm _ (by decide)), ?_, ?_⟩
    · exact ticked_congr tk (fun i hi => ((r1 i (by revert i; decide) (by revert i; decide)).trans (hm i (by revert i; decide))).symm)
        fun i _ => all3 i
    · rw [tr (i := 0x73D) (by decide) (by decide) (by decide)]; exact hd
  · intro i hi
    have ⟨h1, h2⟩ := hmore i hi
    have n (j : UInt16) (hj : ([0x73D, 0x1F8, 0x1F9, 0x340] : List UInt16).contains j = true) : i ≠ j := by
      rintro rfl; rw [hj] at h2; cases h2
    exact (all3 i).trans ((hh.frame i h1).trans ((r1 i (n _ (by decide)) (n _ (by decide))).trans (hm i (n _ (by decide)))))
  · intro i hi
    exact (tr (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (hm i (by revert i; decide))

open Ins Scroll in
/-- The loader's cut, with the cells `more` left alone. What it needs, `need`, puts the loader in one of the cases its own
proof covers. -/
def loadJointIn (A : Area) (hl : A.limitsOk = true) (need : Ram → Prop)
    (hf : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true) (E : A.Loads) (more : List UInt16)
    (hmore : A.loadKeeps more = true) : Joint A where
  cut := loadCut A.G A.ext[0]!
  eff r r' := Loaded A.listEnd A.lastCol r r' ∧ ∀ a ∈ more, r' a = r a
  need := need
  sound := by
    intro x c hpc hpre f hn
    obtain ⟨cs, hf, hlim⟩ := hf _ hn
    have call {a p : UInt8} {m : Ram} (hm : ∀ i, i ≠ 0x73D → m i = c.p.ram i) (hp : p &&& 0x3C = 0x24)
        (hd : c.p.ram 0x71F ≠ 0 ∧ m 0x73D = c.p.ram 0x73D ∨ c.p.ram 0x71F = 0 ∧ 0x20 ≤ c.p.ram 0x73D ∧ m 0x73D = c.p.ram 0x73D - 0x20)
        (c1 : Plan.Core) (J : Is c.p.prg ⟨0xAF8F, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ m c1) :=
      (A.load_call hl hf E hmore hpre f hlim hm hp hd c1 J).mono fun _ h => (⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩ : _ ∧ (_ ∧ _) ∧ _)
    have B {a v} (h : loadCode.contains (a, v) = true) := load_byte f.code (a := a) (v := v) h
    have hpre' := hpre
    simp only [loadCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpre'
    obtain ⟨⟨⟨⟨hs, hpf⟩, h773⟩, h340⟩, hlt⟩ := hpre'
    have hh := f.hold
    have z340 : c.p.ram 0x340 = 0 := by simpa [has, VS.mem] using VS.sub_sound h340 (known_mem hh 0x340)
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpf hh.p)
    have q0 := f.mem.quiet hl
    -- the routine ends without a visit to the loader
    have stop : ∀ {a p : UInt8}, p &&& 0x3C = 0x24 → ∀ c1, Is c.p.prg ⟨0xAF92, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ c.p.ram c1 →
        Thru A.spec V c1 fun c' => (∃ y ∈ (loadCut A.G A.ext[0]!).after x, A.Fit y c') ∧
          (Loaded A.listEnd A.lastCol c.p.ram c'.p.ram ∧ ∀ a ∈ more, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
      intro a p hp c1 J
      refine Thru.done J.bad (by rw [J.ram]; exact q0) ⟨⟨_, List.mem_cons_self, ?_⟩, ⟨.inl fun i _ => by rw [J.ram], fun i _ => by rw [J.ram]⟩, fun i _ => by rw [J.ram]⟩
      refine ⟨fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, by rw [J.ram]; exact f.mem⟩
      refine ⟨by rw [J.regs], by rw [J.regs]; exact hs.symm, rfl, rfl, rfl, by rw [J.regs]; exact flags_mem _ hp,
        by rw [J.regs]; exact irq hp, J.bad, fun d hd => ?_, by rw [J.ram]; exact hh.glob, fun _ _ => rfl⟩
      rw [J.ram]; exact hh.cells d (List.mem_filter.1 hd).1
    have is0 : Is c.p.prg ⟨0xAF6F, c.p.regs.a, c.p.regs.x, c.p.regs.y, 0xF9, c.p.regs.p⟩ c.p.ram c := by
      refine ⟨?_, rfl, rfl, hh.bad, f.ctrl⟩
      have e1 : c.p.regs.pc = 0xAF6F := hh.pc.trans hpc
      have e2 := hh.sp.trans hs
      generalize c.p.regs = g at e1 e2
      obtain ⟨_, _, _, _, _, _⟩ := g
      simp only at e1 e2; subst e1 e2; rfl
    have R (a : UInt16) (h : 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC) : Rom a := ⟨h.1, h.2.1, h.2.2⟩
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_abs (b := 0x73) (c := 0x7) (n := 0xAF72) (R _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF6F) rfl) ?_ c is0
    rw [show base 0x73 7 = 0x773 by decide]
    have f1 := (nz_3C p0 (c.p.ram 0x773)).trans fl
    refine one (cmp_imm (b := 0x6) (n := 0xAF74) (R _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF72) rfl) ?_
    have f2 := (cmp_3C (c.p.ram 0x773) 6 _).trans f1
    refine one (beq (b := 0x1C) (n := 0xAF76) (t := 0xAF92) (R _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF74) rfl) ?_
    by_cases e6 : c.p.ram 0x773 = 6
    · rw [ite_eq_left ((cmp_z _ _ _).2 e6)]; exact stop f2
    rw [ite_eq_right fun h => e6 ((cmp_z _ _ _).1 h)]
    refine one (lda_abs (b := 0x1F) (c := 0x7) (n := 0xAF79) (R _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF76) rfl) ?_
    rw [show base 0x1F 7 = 0x71F by decide]
    have f3 := (nz_3C _ (c.p.ram 0x71F)).trans f2
    refine one (bne (b := 0x14) (n := 0xAF7B) (t := 0xAF8F) (R _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF79) rfl) ?_
    by_cases e0 : c.p.ram 0x71F = 0
    case neg =>
      rw [ite_eq_left ((nz_2 _ _).2 e0)]
      exact call (fun _ _ => rfl) f3 (.inl ⟨e0, rfl⟩)
    rw [ite_eq_right fun h => (nz_2 _ _).1 h e0]
    refine one (lda_abs (b := 0x3D) (c := 0x7) (n := 0xAF7E) (R _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF7B) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    have f4 := (nz_3C _ (c.p.ram 0x73D)).trans f3
    refine one (cmp_imm (b := 0x20) (n := 0xAF80) (R _ (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF7E) rfl) ?_
    have f5 := (cmp_3C (c.p.ram 0x73D) 0x20 _).trans f4
    refine one (bmi (b := 0x10) (n := 0xAF82) (t := 0xAF92) (R _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF80) rfl) ?_
    by_cases ed : (c.p.ram 0x73D - 0x20) &&& 0x80 = 0
    case neg => rw [ite_eq_left (by rw [cmp_n]; exact ed)]; exact stop f5
    rw [ite_eq_right (by rw [cmp_n]; exact not_not_intro ed)]
    have ge : 0x20 ≤ c.p.ram 0x73D := due ed
    have cy := (cmp_c (c.p.ram 0x73D) 0x20 (nz (nz (aluFn 6 (c.p.ram 0x773) 6 (nz p0 (c.p.ram 0x773))).2 (c.p.ram 0x71F)) (c.p.ram 0x73D))).trans (ite_eq_left ge)
    refine one (lda_abs (b := 0x3D) (c := 0x7) (n := 0xAF85) (R _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF82) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    have f6 := (nz_3C _ (c.p.ram 0x73D)).trans f5
    refine one (sbc_imm (b := 0x20) (n := 0xAF87) (R _ (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF85) rfl) ?_
    rw [sbc_val _ _ _ ((Reader.nz_c _ _).trans cy)]
    have f7 := (sbc_3C (c.p.ram 0x73D) 0x20 _).trans f6
    have other (v : UInt8) (i : UInt16) (hi : i ≠ 0x73D) : upd c.p.ram 0x73D v i = c.p.ram i := upd_other _ _ _ _ hi
    have q1 (v : UInt8) : A.spec.out (upd c.p.ram 0x73D v) = false :=
      Area.quiet_keep q0 (fun i hi => other v i (by revert i; decide))
    refine one (sta_abs (b := 0x3D) (c := 0x7) (n := 0xAF8A) (R _ (by decide)) (irq f7) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF87) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    refine one (lda_imm (b := 0x0) (n := 0xAF8C) (R _ (by decide)) (irq f7) (B (by decide)) (B (by decide)) (by decide)) (q1 _) (at_ok (a := 0xAF8A) rfl) ?_
    have f8 := (nz_3C _ 0).trans f7
    refine one (sta_abs (b := 0x40) (c := 0x3) (n := 0xAF8F) (R _ (by decide)) (irq f8) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (q1 _) (at_ok (a := 0xAF8C) rfl) ?_
    rw [show base 0x40 3 = 0x340 by decide]
    refine call (fun i hi => ?_) f8 (.inr ⟨e0, ge, (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)⟩)
    by_cases hi' : i = 0x340
    · subst hi'; rw [upd_same, z340]
    · rw [upd_other _ _ _ _ hi', other _ _ hi]

/-- While its page is at most `lim`. -/
def loadJointKeep (A : Area) (hl : A.limitsOk = true) {lim : UInt8} (hf : A.loadFits lim = true) (E : A.Loads) (more : List UInt16)
    (hmore : A.loadKeeps more = true) : Joint A :=
  loadJointIn A hl (fun r => r 0x725 ≤ lim) (fun _ h => ⟨_, hf, pageCells_mem h⟩) E more hmore

def loadJoint (A : Area) (hl : A.limitsOk = true) {lim : UInt8} (hf : A.loadFits lim = true) (E : A.Loads) : Joint A :=
  let j := loadJointKeep A hl hf E [] rfl
  { cut := j.cut, eff := Loaded A.listEnd A.lastCol, need := j.need, sound := fun h p f n => (j.sound h p f n).mono fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩ }

end Smb.Level.Play

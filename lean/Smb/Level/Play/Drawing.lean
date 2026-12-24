import Smb.Level.Play.EndingCuts
import Smb.Level.Play.FoeRow
import Smb.Level.Play.HeadRun

/-!
# Cells that stay as the level loader has drawn them: the data, and the loader's turn

`Drawing` is data of a level: the loader's own cells behind each of its calls (`own`), and what is known of some followed cells then (`vals`). `Drawing.Holds` is what is carried: in whatever state the loader is, the followed cells are as
`vals` says. A frame may leave a followed cell as it is or set it to a value that is given for it (`soft`).

`Drawing.Turn`: what the data have to satisfy in an area `W` in which the loader's turn (`$AF6F` to `$AF92`) is run: one check for each call, and lists. `Drawing.turnJ`: then the turn is a cut that keeps `Holds`, and the loader does
not go back (`Past`). Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What the loader has drawn. -/
structure Drawing where
  /-- The calls 0 to `last - 1` are looked at. -/
  last : Nat
  /-- The loader's cells behind `i` calls. -/
  own : Nat → Cells
  /-- `$71F` then: with 0 the loader waits for the screen. -/
  task : Nat → UInt8
  /-- The followed cells behind `i` calls. -/
  vals : Nat → Cells
  /-- What call `i` draws of them. -/
  fresh : Nat → Cells
  /-- What call `i` writes, but for `$73D`. -/
  writes : Nat → List (UInt16 × UInt16)
  /-- All that the calls write. -/
  ranges : List (UInt16 × UInt16)
  /-- The cells that a frame leaves alone up to the loader's turn, and behind it. -/
  held : List UInt16
  /-- The others: it leaves them alone or writes one of these values. -/
  soft : Cells

namespace Drawing
variable (D : Drawing) {W : Area} {r s x y u v : Ram} {i j : Nat}

/-- **What is carried.** -/
def Holds (r : Ram) : Prop := ∀ i ≤ D.last, Known (D.own i) r → Known (D.vals i) r
/-- The loader's place does not go back. -/
def Past (r r' : Ram) : Prop := ∀ i ≤ D.last, Known (D.own i) r → ∃ j, i ≤ j ∧ j ≤ D.last ∧ Known (D.own j) r'
/-- What a frame does. -/
def Keeps (r r' : Ram) : Prop := (D.Holds r → D.Holds r') ∧ D.Past r r'
/-- All the calls are done. -/
def AtEnd (r : Ram) : Prop := Known (D.own D.last) r
/-- What a part of a frame does that is not the loader's. -/
def Same (r s : Ram) : Prop := (∀ a ∈ D.held, s a = r a) ∧ ∀ d ∈ D.soft, s d.1 = r d.1 ∨ d.2.mem (s d.1) = true

/-! ## The loader's call as a table -/

/-- `$73D`, the way of the screen since the last column: with 32 the loader starts again. -/
def low32 : VS := .set ((List.range 0x20).map Nat.toUInt8)
def due32 : VS := .set ((List.range 0xE0).map fun n => (0x20 + n).toUInt8)
theorem mem_low32 {v : UInt8} : low32.mem v = true ↔ v.toNat < 0x20 := by
  have : ∀ v ∈ allBytes, low32.mem v = decide (v.toNat < 0x20) := by native_decide
  rw [this v (mem_allBytes _), decide_eq_true_eq]
theorem mem_due32 {v : UInt8} : due32.mem v = true ↔ 0x20 ≤ v.toNat := by
  have : ∀ v ∈ allBytes, due32.mem v = decide (0x20 ≤ v.toNat) := by native_decide
  rw [this v (mem_allBytes _), decide_eq_true_eq]

/-- **Call `i`.** -/
def fams (i : Nat) : List Family :=
  let did := [none2 ++ D.own (i + 1) ++ D.fresh i, next6 ++ D.own (i + 1) ++ D.fresh i, none2 ++ D.own i]
  if D.task i ≠ 0 then [⟨D.writes i, [⟨sorted (D.own i ++ none2), did⟩]⟩]
  else [⟨[], [⟨sorted (D.own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ D.own i]⟩]⟩,
    ⟨(0x73D, 0x73D) :: D.writes i, [⟨sorted (D.own i ++ none2 ++ [(0x73D, due32)]), did⟩]⟩]

/-- The loader's turn. What is known behind it is in the area's memory condition and in `Keeps`. -/
def cut (W : Area) : Cut where
  pc := 0xAF6F
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b && (known W.G b 0x340).sub (.set [0])
  after b := [pastBox b 0xAF92 D.ranges none2, pastBox b 0xAF92 D.ranges next6]

/-! ## What the data have to satisfy -/

/-- `d` is said by the list `l`. -/
def told (l : Cells) (d : UInt16 × VS) : Bool := l.any fun e => e.1 == d.1 && e.2.sub d.2
theorem told_mem {l : Cells} {d : UInt16 × VS} (t : told l d = true) (h : Known l r) : d.2.mem (r d.1) = true := by
  obtain ⟨e, he, k⟩ := List.any_eq_true.1 t
  rw [Bool.and_eq_true, beq_iff_eq] at k
  exact VS.sub_sound k.2 (k.1 ▸ h e he)

/-- `ranges` has all that the calls write. -/
def withinOk : Bool := (List.range D.last).all fun i => (D.fams i).all fun F => (List.range 0x800).all fun a => inRanges D.ranges a.toUInt16 || !inRanges F.writes a.toUInt16
/-- A followed cell is known behind a call because the call has drawn it, or because it was known in front of it and the call leaves it alone. -/
def sayOk : Bool := (List.range D.last).all fun i => (D.fams i).all fun F =>
  ((D.vals i).all fun d => decide (d.1 < 0x800) && !inRanges F.writes d.1) &&
  (D.vals (i + 1)).all fun d => told (D.fresh i) d || (told (D.vals i) d && decide (d.1 < 0x800) && !inRanges F.writes d.1)
/-- Its own cells are held, and the followed ones are held too, or what a frame may write there is allowed at any time. -/
def keptOk : Bool := (List.range (D.last + 1)).all fun i => ((D.own i).all fun d => D.held.contains d.1) &&
  (D.vals i).all fun d => D.held.contains d.1 || D.soft.any fun e => e.1 == d.1 && e.2.sub d.2
/-- The return address of the interrupt is not in the calls' way. -/
def savedOk : Bool := saved.all fun a => decide (a < 0x800) && !inRanges D.ranges a

/-- **`D` is right in `W`.** -/
structure Turn (W : Area) : Prop where
  /-- No state is taken for another. -/
  inj : ∀ {i j r}, i ≤ D.last → j ≤ D.last → Known (D.own i) r → Known (D.own j) r → i = j
  /-- `W` knows that the loader is in one of the states. -/
  placed : ∀ {r}, W.Mem r → ∃ i ≤ D.last, Known (D.own i) r
  calls : ∀ i < D.last, ∃ h, W.familiesOk h .top 0xAF6F 0xAF92 0xF9 (D.fams i) = true
  within : D.withinOk = true
  say : D.sayOk = true
  kept : D.keptOk = true
  saved : D.savedOk = true

variable {D}
namespace Turn
variable (T : D.Turn W)
include T

theorem holds_at (hi : i ≤ D.last) (o : Known (D.own i) r) (k : Known (D.vals i) r) : D.Holds r := fun j hj o' => by
  obtain rfl := T.inj hi hj o o'
  exact k
theorem past_at (hi : i ≤ D.last) (o : Known (D.own i) r) (h : i ≤ j) (hj : j ≤ D.last) (k : Known (D.own j) s) : D.Past r s := fun i' hi' o' => by
  obtain rfl := T.inj hi hi' o o'
  exact ⟨j, h, hj, k⟩

theorem kept_in (hi : i ≤ D.last) : (∀ d ∈ D.own i, d.1 ∈ D.held) ∧ ∀ d ∈ D.vals i, d.1 ∈ D.held ∨ ∃ e ∈ D.soft, e.1 = d.1 ∧ e.2.sub d.2 = true := by
  have t := List.all_eq_true.1 T.kept i (List.mem_range.2 (Nat.lt_succ_of_le hi))
  simpa only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem, beq_iff_eq] using t
theorem own_same (hi : i ≤ D.last) (k : ∀ a ∈ D.held, s a = r a) : Known (D.own i) r ↔ Known (D.own i) s :=
  ⟨fun o d hd => by rw [k _ ((T.kept_in hi).1 d hd)]; exact o d hd, fun o d hd => by rw [← k _ ((T.kept_in hi).1 d hd)]; exact o d hd⟩

/-- **The rest of a frame keeps it.** -/
theorem same (h : D.Holds r) (k : D.Same r s) : D.Holds s := fun i hi o d hd => by
  have was := h i hi ((T.own_same hi k.1).2 o) d hd
  rcases (T.kept_in hi).2 d hd with m | ⟨e, he, e1, e2⟩
  · rw [k.1 _ m]; exact was
  · rcases k.2 e he with q | q
    · rw [e1] at q; rw [q]; exact was
    · rw [e1] at q; exact VS.sub_sound e2 q
theorem past_same (h : D.Past x y) (k1 : ∀ a ∈ D.held, x a = u a) (k2 : ∀ a ∈ D.held, v a = y a) : D.Past u v := fun i hi o => by
  obtain ⟨j, a, b, k⟩ := h i hi ((T.own_same hi k1).1 o)
  exact ⟨j, a, b, (T.own_same b k2).1 k⟩
theorem still (k : D.Same x y) : D.Keeps x y := ⟨fun S => T.same S k, T.past_same (x := x) (y := x) (fun i hi o => ⟨i, Nat.le_refl i, hi, o⟩) (fun _ _ => rfl) k.1⟩
theorem keeps_same (h : D.Keeps x y) (k1 : D.Same u x) (k2 : D.Same y v) : D.Keeps u v := ⟨fun S => T.same (h.1 (T.same S k1)) k2, T.past_same h.2 k1.1 k2.1⟩
theorem end_same (k : D.Same r s) (n : ¬ D.AtEnd r) : ¬ D.AtEnd s := fun o => n ((T.own_same (Nat.le_refl _) k.1).2 o)

/-! ## The turn -/

/-- **One turn**: nothing, or the next call. -/
theorem run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : W.Mem c.p.ram) (n : c.p.ram 0x340 = 0) (g : ¬ D.AtEnd c.p.ram) :
    Thru W.spec V c fun c' => W.Across 0xAF92 0xF9 D.ranges c.p.ram c' ∧ D.Keeps c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, le, o⟩ := T.placed m
  have lt : i < D.last := Nat.lt_of_le_of_ne le fun e => g (by unfold AtEnd; rw [← e]; exact o)
  have hi : i ∈ List.range D.last := List.mem_range.2 lt
  have z : Known none2 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have left {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known p r := fun d hd => k d (List.mem_append_left _ hd)
  have right {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known q r := fun d hd => k d (List.mem_append_right _ hd)
  obtain ⟨hint, calls⟩ := T.calls i lt
  have go {F : Family} (hF : F ∈ D.fams i) {q : Case} (hq : q ∈ F.cases) (hp : Known q.pre c.p.ram)
      (posts : ∀ l ∈ q.posts, l = none2 ++ D.own (i + 1) ++ D.fresh i ∨ l = next6 ++ D.own (i + 1) ++ D.fresh i ∨ l = none2 ++ D.own i) :
      Thru W.spec V c fun c' => W.Across 0xAF92 0xF9 D.ranges c.p.ram c' ∧ D.Keeps c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    refine (Area.did calls hF hq h fl rfl hp m).mono fun c' ⟨a, _, l, hl, k⟩ => ?_
    have a' : W.Across 0xAF92 0xF9 D.ranges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun b hb hw => a.same b hb (by
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 T.within i hi) F hF) b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
      rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
      simpa using this)⟩
    have say := List.all_eq_true.1 (List.all_eq_true.1 T.say i hi) F hF
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at say
    have next (k1 : Known (D.own (i + 1)) c'.p.ram) (k2 : Known (D.fresh i) c'.p.ram) : D.Keeps c.p.ram c'.p.ram := ⟨fun S =>
      T.holds_at (i := i + 1) lt k1 fun d hd => by
        rcases say.2 d hd with t | ⟨⟨t, l⟩, w⟩
        · exact told_mem t k2
        · rw [a.same d.1 l w]; exact told_mem t (S i le o), T.past_at le o (Nat.le_succ i) lt k1⟩
    rcases posts l hl with rfl | rfl | rfl
    · exact ⟨a', next (right (left k)) (right k), .inl (left (left k))⟩
    · exact ⟨a', next (right (left k)) (right k), .inr (left (left k))⟩
    · exact ⟨a', ⟨fun S => T.holds_at le (right k) fun d hd => by rw [a.same d.1 (say.1 d hd).1 (say.1 d hd).2]; exact S i le o d hd, T.past_at le o (Nat.le_refl i) le (right k)⟩, .inl (left k)⟩
  have three : ∀ l ∈ [none2 ++ D.own (i + 1) ++ D.fresh i, next6 ++ D.own (i + 1) ++ D.fresh i, none2 ++ D.own i],
      l = none2 ++ D.own (i + 1) ++ D.fresh i ∨ l = next6 ++ D.own (i + 1) ++ D.fresh i ∨ l = none2 ++ D.own i := fun l hl => by simpa using hl
  have most : Known (D.own i ++ none2) c.p.ram := fun d hd => (List.mem_append.1 hd).elim (o d) (z d)
  by_cases t : D.task i = 0
  · have e : D.fams i = _ := ite_eq_right (not_not_intro t)
    by_cases d : 0x20 ≤ (c.p.ram 0x73D).toNat
    · refine go (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (List.mem_singleton.2 rfl) (fun x hx => ?_) three
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact mem_due32.2 d
    · refine go (by rw [e]; exact List.mem_cons_self) (List.mem_singleton.2 rfl) (fun x hx => ?_) fun l hl => .inr (.inr (List.mem_singleton.1 hl))
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact mem_low32.2 (by show (c.p.ram 0x73D).toNat < 0x20; omega)
  · have e : D.fams i = _ := ite_eq_left t
    exact go (by rw [e]; exact List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) (fun x hx => most x (mem_sorted hx)) three
end Turn

/-- **The loader's turn as a cut.** -/
def turnJ (T : D.Turn W) : Joint W where
  cut := D.cut W
  eff := D.Keeps
  need r := ¬ D.AtEnd r
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [cut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    refine (T.run at_ fl f.mem z g).mono ?_
    rintro c' ⟨a, e, k⟩
    refine ⟨?_, e, fun i hi => ?_⟩
    · rcases k with k | k
      · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩
    · have s := List.all_eq_true.1 T.saved i hi
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at s
      exact a.same i s.1 s.2
end Drawing

#print axioms Drawing.turnJ
end Smb.Level.Play

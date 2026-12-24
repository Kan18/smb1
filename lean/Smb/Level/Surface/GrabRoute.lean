import Smb.Level.Play.Route

/-!
# A frame in two halves, the second checked for each kind of state at the enemies by itself

`Halt.Parts` where each kind of state has its own cuts and its own list of cells to follow (`Tail`), and the kinds need not be the boxes at which the first half ends. The proofs are those of
`Play/Route.lean`. Nothing here is about one level.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level

/-- A kind of state at the enemies: what is known of the cells, what is followed from there, and the cuts. -/
structure Tail (A : Area) where
  cells : Cells
  m : Follow
  js : List (Station A)
def tailAt (pc : UInt16) (l : Cells) : Box := { extEntry pc 0xF9 with cells := l }
def Holding (l : Cells) (r : Ram) : Prop := ∀ d ∈ l, d.2.mem (r d.1) = true

/-- What a frame does, from its two halves. -/
def Forked {A : Area} (last : List Box) (m1 : Follow) (e1 : List (Play.Kind × (Ram → Ram → Prop) × Follow)) (K : List (Tail A)) (r r' : Ram) : Prop :=
  Trip true false m1 e1 r r' ∨ ∃ s, ∃ k ∈ K, Knows last s ∧ Holding k.cells s ∧ Trip false true m1 e1 r s ∧ Trip true true k.m (effs2 k.js) s r'

structure Forks (A : Area) (w : List UInt16) (st : Cells) (last : UInt16 × List Box) (m1 : Follow) (js1 : List (Station A)) (K : List (Tail A)) : Prop where
  start : A.startOk w = true
  gate : ∃ h, A.gateOk h w = true
  head : ∃ h, A.tripOk h (some last) none m1 (cuts2 js1) [gateBox st] [] = true
  tails : ∀ k ∈ K, ∃ h, A.tripOk h none none k.m (cuts2 k.js) [tailAt last.1 k.cells] [] = true
  plain : ∀ y ∈ last.2, y = tailAt last.1 y.cells
  pick : ∀ s, Knows last.2 s → ∃ k ∈ K, Holding k.cells s
  within : (m1.cells ++ st.map (·.1)).all w.contains = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true

variable {A : Area} {w : List UInt16} {st : Cells} {last : UInt16 × List Box} {m1 : Follow} {js1 : List (Station A)} {K : List (Tail A)}

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem Forks.body (k : Forks A w st last m1 js1 K) {c : Plan.Core} (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (mm : A.Mem c.p.ram) (n1 : Needs2 m1 js1 c.p.ram)
    (n2 : ∀ k ∈ K, ∀ s, Needs2 k.m k.js s) :
    Thru A.spec [] c (A.Ran (Forked last.2 m1 (effs2 js1) K) c.p.ram) := by
  have hl := Area.startOk_limits k.start
  obtain ⟨g, hg⟩ := k.gate
  obtain ⟨h1, hh⟩ := k.head
  have wi := k.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine (A.start k.start h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ w) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : A.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl k.ext _ _ _ _ hg (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ w) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : m1.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a (List.mem_append_left _ ha))
  have f2' : A.Fit (gateBox st) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [w2 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd
  refine (Thru.drop (Area.trip hl k.ext _ _ _ _ _ hh (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (n1.after still))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, d, e, s, .inl t⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  have kn : Knows last.2 c3.p.ram := ⟨y, hy, f3.hold.cells⟩
  obtain ⟨t2, ht2, kt⟩ := k.pick _ kn
  obtain ⟨h2', ht⟩ := k.tails t2 ht2
  have f4 : A.Fit (tailAt last.1 t2.cells) c3 := by
    have f3 := f3
    rw [k.plain y hy] at f3
    exact ⟨f3.code, f3.ctrl, { f3.hold with cells := kt }, f3.mem⟩
  refine (Thru.drop (Area.trip hl k.ext _ _ _ _ _ ht (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f4 (n2 t2 ht2 _))).mono fun c4 T => ?_
  cases T with
  | done a b d e s' t' => exact ⟨a, b, d, e, fun i hi => (s' i hi).trans (s i hi), .inr ⟨_, t2, ht2, kn, kt, t, t'⟩⟩
  | fit l e => cases e

/-- **A handler run.** -/
theorem Forks.route (k : Forks A w st last m1 js1 K) {c : Plan.Core}
    (he : Entry A.Between c) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n1 : Needs2 m1 js1 c.p.ram)
    (n2 : ∀ k ∈ K, ∀ s, Needs2 k.m k.js s) :
    Safe A.spec c ∧ ∀ n c', Tick A.spec c n c' →
      n = 1 ∧ Entry (fun r => A.Between r ∧ Forked last.2 m1 (effs2 js1) K c.p.ram r) c' := by
  have hs := k.start
  have quiet : A.spec.out c.p.ram = false := he.ram.mem.quiet (Area.startOk_limits hs)
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  have wi := k.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := k.body (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact hst) (by rw [ram5]; exact he.ram.mem) (by rw [ram5]; exact n1)
    n2
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound k.low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

#print axioms Forks.route
end Smb.Level.Surface.Grab

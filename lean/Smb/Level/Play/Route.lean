import Smb.Level.Play.Trip
import Smb.Level.Play.Handler
import Smb.Level.Play.Cuts

/-!
# A handler run from three checks: to the pause test, to the enemies, to the end

The first check, from `$80E4` to the pause test at `$80F0`, is the same for every kind of frame and leaves the followed cells
alone. The second starts from what is known of the kind of frame and ends at the boxes `last`; the third goes on from there
to `$8178`, and several kinds of frame may share it. `Area.route` is `Area.handler` for the three.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The facts `l`, in the order of the addresses. -/
def sorted (l : Cells) : Cells := l.foldl (fun acc d => Cells.set acc d.1 d.2) []

theorem mem_sorted {l : Cells} {d : UInt16 × VS} (h : d ∈ sorted l) : d ∈ l := by
  have go : ∀ (l acc : Cells), d ∈ l.foldl (fun acc d => Cells.set acc d.1 d.2) acc → d ∈ acc ∨ d ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ h => .inl h
    | cons e l ih =>
      intro acc h
      rcases ih _ h with h | h
      · rcases mem_set h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  exact (go l [] h).resolve_left List.not_mem_nil

/-- Every state at the pause test in which `st` holds. -/
def gateBox (st : Cells) : Box := { extEntry 0x80F0 0xFC with cells := sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ st) }

/-- The way to the pause test: it leaves the cells `w` alone. -/
def Area.gateOk (A : Area) (hints : String) (w : List UInt16) : Bool :=
  A.tripOk hints (some (0x80F0, [gateBox []])) none { held := w } [] [startBox []] []

/-- What is known of the cells at one of the boxes. -/
def Knows (bs : List Box) (r : Ram) : Prop := ∃ y ∈ bs, ∀ d ∈ y.cells, d.2.mem (r d.1) = true

/-- What a frame does, from its two halves. -/
def Halves (last : List Box) (m1 : Follow) (e1 : List (Kind × (Ram → Ram → Prop) × Follow)) (m2 : Follow)
    (e2 : List (Kind × (Ram → Ram → Prop) × Follow)) (r r' : Ram) : Prop :=
  Trip true false m1 e1 r r' ∨ ∃ s, Knows last s ∧ Trip false true m1 e1 r s ∧ Trip true true m2 e2 s r'

/-- The state at the end of the frame's body. -/
structure Area.Ran (A : Area) (R : Ram → Ram → Prop) (r : Ram) (c : Plan.Core) : Prop where
  here : At 0x8178 0xFB c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem c.p.ram
  two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6
  same : ∀ a ∈ saved, c.p.ram a = r a
  rel : R r c.p.ram

/-- The checks and the needs of a kind of frame. -/
structure Area.Kinds (A : Area) (w : List UInt16) (st : Cells) (last : UInt16 × List Box) (m1 : Follow) (js1 : List (Station A)) (m2 : Follow)
    (js2 : List (Station A)) : Prop where
  start : A.startOk w = true
  gate : ∃ h, A.gateOk h w = true
  head : ∃ h, A.tripOk h (some last) none m1 (cuts2 js1) [gateBox st] [] = true
  tail : ∃ h, A.tripOk h none none m2 (cuts2 js2) last.2 [] = true
  within : (m1.cells ++ st.map (·.1)).all w.contains = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true

variable {A : Area} {w : List UInt16} {st : Cells} {last : UInt16 × List Box} {m1 : Follow} {js1 : List (Station A)} {m2 : Follow}
  {js2 : List (Station A)}

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem Area.Kinds.body (k : A.Kinds w st last m1 js1 m2 js2) {c : Plan.Core} (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (mm : A.Mem c.p.ram) (n1 : Needs2 m1 js1 c.p.ram)
    (n2 : ∀ s, A.Mem s → Knows last.2 s → Trip false true m1 (effs2 js1) c.p.ram s → Needs2 m2 js2 s) :
    Thru A.spec [] c (A.Ran (Halves last.2 m1 (effs2 js1) m2 (effs2 js2)) c.p.ram) := by
  have hl := Area.startOk_limits k.start
  obtain ⟨g, hg⟩ := k.gate
  obtain ⟨h1, hh⟩ := k.head
  obtain ⟨h2', ht⟩ := k.tail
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
  refine (Thru.drop (Area.trip hl k.ext _ _ _ _ _ ht (.inl ⟨hy, rfl⟩) f3 (n2 _ f3.mem kn t))).mono fun c4 T => ?_
  cases T with
  | done a b d e s' t' => exact ⟨a, b, d, e, fun i hi => (s' i hi).trans (s i hi), .inr ⟨_, kn, t, t'⟩⟩
  | fit l e => cases e

/-- **A handler run.** -/
theorem Area.Kinds.route (k : A.Kinds w st last m1 js1 m2 js2) {c : Plan.Core}
    (he : Entry A.Between c) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n1 : Needs2 m1 js1 c.p.ram)
    (n2 : ∀ s, A.Mem s → Knows last.2 s → Trip false true m1 (effs2 js1) c.p.ram s → Needs2 m2 js2 s) :
    Safe A.spec c ∧ ∀ n c', Tick A.spec c n c' →
      n = 1 ∧ Entry (fun r => A.Between r ∧ Halves last.2 m1 (effs2 js1) m2 (effs2 js2) c.p.ram r) c' := by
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
    (by rw [ram5]; exact n2)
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

#print axioms Area.Kinds.route
end Smb.Level.Play

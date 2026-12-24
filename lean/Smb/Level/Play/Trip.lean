import Smb.Level.Play.Start

/-!
# Frames that must pass a cut, and frames checked in pieces that several kinds of frame share

A `Trail` lets a frame go around any cut. Here a cut is a `Station` of one of three kinds: every frame gets to it
(`must`, or `each`: then every box behind the cut gets a run of its own, as behind any cut whose mode is `solo`), a frame ends before it or gets to it (`gate`, the pause), or a frame may go around it (`opt`, the push out of a
wall). `Trip` is what such a frame does to the cells that are followed.

The region need not end at `$8178`: it may end at given boxes (`last`), from which another check goes on. So the second half
of a frame, the enemies, is checked once for several kinds of frame.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

inductive Kind
  | must
  | each
  | gate
  | opt
  deriving DecidableEq

/-- How the cells change. `g`: a frame that ended before a gate counts. `e`: a frame that has the whole list behind it
counts. -/
def Trip (g e : Bool) : Follow → List (Kind × (Ram → Ram → Prop) × Follow) → Ram → Ram → Prop
  | m, [], r, r' => e = true ∧ m.Still r r'
  | m, s :: es, r, r' => (s.1 = .opt ∧ Trip g e m es r r') ∨ (s.1 = .gate ∧ g = true ∧ m.Still r r') ∨
      ∃ a b, m.Still r a ∧ s.2.1 a b ∧ Trip g e s.2.2 es b r'

theorem Trip.after {g e : Bool} {m : Follow} {r r1 r' : Ram} (h : m.Still r r1) : ∀ {es}, Trip g e m es r1 r' → Trip g e m es r r'
  | [], t => ⟨t.1, h.trans t.2⟩
  | _ :: _, .inl t => .inl ⟨t.1, Trip.after h t.2⟩
  | _ :: _, .inr (.inl t) => .inr (.inl ⟨t.1, t.2.1, h.trans t.2.2⟩)
  | _ :: _, .inr (.inr ⟨a, b, s, k, t⟩) => .inr (.inr ⟨a, b, h.trans s, k, t⟩)

/-- Where a part may stop: whether at `$8178`, and at which addresses. -/
def waits (last : Option UInt16) : List (Kind × UInt16) → Bool × List UInt16
  | [] => match last with
    | none => (true, [])
    | some pc => (false, [pc])
  | (.must, pc) :: _ => (false, [pc])
  | (.each, pc) :: _ => (false, [pc])
  | (.gate, pc) :: _ => (true, [pc])
  | (.opt, pc) :: js => let w := waits last js; (w.1, pc :: w.2)

/-- A place to stop, with nothing of a cut's. -/
def bareCut (pc : UInt16) : Cut := { pc, pre := fun _ => true, after := fun _ => [] }

/-- One part: whether its check passes, and the boxes that wait at a cut after it. -/
def Area.tripRes (A : Area) (hints : String) (root : Option UInt8) (m : Follow) (w : Bool × List UInt16) (E pend : List Box) :
    Bool × List Box :=
  if E.isEmpty then (true, pend) else
  let cs := w.2.map bareCut
  let (o, ps) := A.solvedPart hints root m cs E
  let p := ps[ps.size - 1]!
  (A.partOk o ps m cs E && (w.1 || p.exits.isEmpty) && p.aborts.all (fun b => w.2.contains b.pc), pend ++ p.aborts)

/-- The parts from `E` on, through the cuts `js`, to `$8178` or to the boxes `last`. -/
def Area.tripOk (A : Area) (hints : String) (last : Option (UInt16 × List Box)) :
    Option UInt8 → Follow → List (Kind × Cut × Follow) → List Box → List Box → Bool
  | root, m, [], E, pend =>
    let r := A.tripRes hints root m (waits (last.map (·.1)) []) E pend
    r.1 && r.2.all fun b => match last with
      | none => false
      | some l => l.2.any (Box.le A.G b)
  | root, m, j :: js, E, pend =>
    let r := A.tripRes hints root m (waits (last.map (·.1)) ((j :: js).map fun j => (j.1, j.2.1.pc))) E pend
    let now := r.2.filter (·.pc == j.2.1.pc)
    let rest := r.2.filter (·.pc != j.2.1.pc)
    r.1 && now.all j.2.1.pre && (j.1 == .opt || rest.isEmpty) &&
      if j.1 == .each || j.2.2.solo then ((now.flatMap j.2.1.after).all fun b => A.tripOk hints last (some j.2.1.root) j.2.2 js [b] []) &&
        (rest.isEmpty || A.tripOk hints last (some j.2.1.root) j.2.2 js [] rest)
      else A.tripOk hints last (some j.2.1.root) j.2.2 js (now.flatMap j.2.1.after) rest

/-- A cut with its proof, its kind, and the mode of the part behind it. -/
abbrev Station (A : Area) := Kind × Joint A × Follow

def cuts2 {A : Area} (js : List (Station A)) : List (Kind × Cut × Follow) := js.map fun j => (j.1, j.2.1.cut, j.2.2)
def effs2 {A : Area} (js : List (Station A)) : List (Kind × (Ram → Ram → Prop) × Follow) := js.map fun j => (j.1, j.2.1.eff, j.2.2)

/-- Whatever the cuts do, each finds what it needs. -/
def Needs2 {A : Area} : Follow → List (Station A) → Ram → Prop
  | _, [], _ => True
  | m, j :: js, r => (j.1 = .opt → Needs2 m js r) ∧ ∀ a, m.Still r a → j.2.1.need a ∧ ∀ b, j.2.1.eff a b → Needs2 j.2.2 js b

theorem Needs2.after {A : Area} {m : Follow} {r r1 : Ram} (h : m.Still r r1) : ∀ {js : List (Station A)}, Needs2 m js r → Needs2 m js r1
  | [], _ => trivial
  | _ :: _, ⟨n, k⟩ => ⟨fun e => (n e).after h, fun a ha => k a (h.trans ha)⟩

theorem Needs2.trivial {A : Area} : ∀ {m : Follow} {js : List (Station A)} (_ : ∀ j ∈ js, ∀ r, j.2.1.need r) (r : Ram), Needs2 m js r
  | _, [], _, _ => True.intro
  | _, j :: _, h, r => ⟨fun _ => Needs2.trivial (fun k hk => h k (List.mem_cons_of_mem _ hk)) r, fun a _ =>
      ⟨h j List.mem_cons_self a, fun b _ => Needs2.trivial (fun k hk => h k (List.mem_cons_of_mem _ hk)) b⟩⟩

/-- How such a region ends: at `$8178` with the memory condition, or at a box of `last`. -/
inductive Area.Trips (A : Area) (last : Option (UInt16 × List Box)) (m : Follow) (es : List (Kind × (Ram → Ram → Prop) × Follow)) (r : Ram)
    (c : Plan.Core) : Prop
  | done (here : At 0x8178 0xFB c) (flags : c.p.regs.p &&& 0x3C = 0x24) (mem : A.Mem c.p.ram)
      (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (same : ∀ a ∈ saved, c.p.ram a = r a) (trip : Trip true last.isNone m es r c.p.ram)
  | fit (l : UInt16 × List Box) (hl : last = some l) (box : ∃ y ∈ l.2, A.Fit y c) (same : ∀ a ∈ saved, c.p.ram a = r a)
      (trip : Trip false true m es r c.p.ram)

theorem Area.Trips.after {A : Area} {last : Option (UInt16 × List Box)} {m : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r1 : Ram}
    {c : Plan.Core} (d : A.Trips last m es r1 c) (s : ∀ a ∈ saved, r1 a = r a) (h : m.Still r r1) : A.Trips last m es r c := by
  cases d with
  | done a b d e f g => exact .done a b d e (fun x hx => (f x hx).trans (s x hx)) (g.after h)
  | fit l a b f g => exact .fit l a b (fun x hx => (f x hx).trans (s x hx)) (g.after h)

/-- Where a part may end at `$8178`, the trip may. -/
theorem waits_ends {last : Option UInt16} {m : Follow} {r r' : Ram} (h : m.Still r r') : ∀ {es : List (Kind × (Ram → Ram → Prop) × Follow)}
    {ks : List (Kind × UInt16)}, ks.map (·.1) = es.map (·.1) → (waits last ks).1 = true → Trip true last.isNone m es r r'
  | [], [], _, w => ⟨by cases last <;> simp_all [waits], h⟩
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | s :: es, (k, pc) :: ks, e, w => by
    simp only [List.map_cons, List.cons.injEq] at e
    cases k with
    | must => simp [waits] at w
    | each => simp [waits] at w
    | gate => exact .inr (.inl ⟨e.1.symm, rfl, h⟩)
    | opt => exact .inl ⟨e.1.symm, waits_ends h e.2 (by simpa [waits] using w)⟩

theorem Fit.le {A : Area} {b l : Box} {c : Plan.Core} (h : Box.le A.G b l = true) (f : A.Fit b c) : A.Fit l c :=
  ⟨f.code, f.ctrl, { holds_le f.hold h with frame := fun _ _ => rfl }, f.mem⟩

/-- **The parts make up the region.** -/
theorem Area.trip {A : Area} {hints : String} {last : Option (UInt16 × List Box)} (hl : A.limitsOk = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) :
    ∀ (js : List (Station A)) (root : Option UInt8) (m : Follow) (E pend : List Box), A.tripOk hints last root m (cuts2 js) E pend = true →
      ∀ {x : Box} {c : Plan.Core} {m0 : Follow}, (x ∈ E ∧ m0 = m ∨ x ∈ pend) → A.Fit x c → Needs2 m0 js c.p.ram →
        Thru A.spec V c (A.Trips last m0 (effs2 js) c.p.ram) := by
  have part1 (es : List (Kind × (Ram → Ram → Prop) × Follow)) (ks : List (Kind × UInt16)) (hk : ks.map (·.1) = es.map (·.1))
      (root : Option UInt8) (m : Follow) (E pend : List Box)
      (N : Follow → Ram → Prop) (hN : ∀ {m0 : Follow} {r r1 : Ram}, m0.Still r r1 → N m0 r → N m0 r1)
      (hp : (A.tripRes hints root m (waits (last.map (·.1)) ks) E pend).1 = true)
      (R : ∀ {x : Box} {c : Plan.Core} {m0 : Follow}, x ∈ (A.tripRes hints root m (waits (last.map (·.1)) ks) E pend).2 →
        A.Fit x c → N m0 c.p.ram → Thru A.spec V c (A.Trips last m0 es c.p.ram)) {x : Box} {c : Plan.Core} {m0 : Follow}
      (hx : x ∈ E ∧ m0 = m ∨ x ∈ pend) (f : A.Fit x c) (n : N m0 c.p.ram) : Thru A.spec V c (A.Trips last m0 es c.p.ram) := by
    unfold Area.tripRes at hp R
    by_cases hE : E.isEmpty = true
    · rw [List.isEmpty_iff.1 hE] at hx
      simp only [hE, ite_true] at R
      exact R (hx.resolve_left fun h => absurd h.1 List.not_mem_nil) f n
    · simp only [hE, ite_false, Bool.false_eq_true] at hp R
      rcases hx with ⟨hx, rfl⟩ | hx
      · have we := fun {r r'} (h : m0.Still r r') => waits_ends (last := last.map (·.1)) (r := r) (r' := r') h hk
        generalize waits (last.map (·.1)) ks = w at hp R we
        generalize A.solvedPart hints root m0 (w.2.map bareCut) E = sol at hp R
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hp
        obtain ⟨⟨hpart, hexit⟩, hab⟩ := hp
        have hr : A.rootOk sol.2[sol.2.size - 1]! m0 (w.2.map bareCut) E = true := by
          simp only [Area.partOk, Bool.and_eq_true] at hpart; exact hpart.2
        refine (Area.part hl hpart ext hx f).bind ?_
        rintro c1 ⟨y, hy, g, sv, same⟩
        rcases List.mem_append.1 hy with hy | hy
        · -- it ended at `$8178`
          simp only [Area.rootOk, Bool.and_eq_true] at hr
          have hex := hr.1.1.1.1.1.2
          simp only [List.all_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at hex
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex y hy
          have hh := g.hold
          have one {a : UInt16} {u : UInt8} (h : (known A.G y a).sub (.set [u]) = true) : c1.p.ram a = u := by
            simpa [VS.mem] using VS.sub_sound h (known_mem hh a)
          have end_ : w.1 = true := hexit.resolve_right fun h => by
            rw [List.isEmpty_iff.1 h] at hy; exact absurd hy List.not_mem_nil
          refine Thru.here hh.bad (g.mem.quiet hl) (.done ⟨hh.pc.trans h1, g.code, hh.bad, hh.i, g.ctrl, hh.sp.trans h2⟩
            (mem_flags _ (VS.sub_sound h3 hh.p)) g.mem (h4.imp one one) sv ?_)
          have := we same end_
          simpa only [Option.isNone_map] using this
        · exact (R (List.mem_append_right _ hy) g (hN same n)).mono fun _ d => d.after sv same
      · exact R (List.mem_append_left _ hx) f n
  intro js
  induction js with
  | nil =>
    intro root m E pend h x c m0 hx f n
    simp only [cuts2, List.map_nil, Area.tripOk, Bool.and_eq_true, List.all_eq_true] at h
    refine part1 [] [] rfl root m E pend (fun _ _ => True) (fun _ _ => trivial) h.1 (fun {x c m0} hx f _ => ?_) hx f trivial
    have k := h.2 x hx
    cases last with
    | none => cases k
    | some l =>
      obtain ⟨y, hy, k⟩ := List.any_eq_true.1 k
      exact Thru.here f.hold.bad (f.mem.quiet hl) (.fit l rfl ⟨y, hy, Fit.le k f⟩ (fun _ _ => rfl) ⟨rfl, .refl _ _⟩)
  | cons j js ih =>
    intro root m E pend h x c m0 hx f n
    simp only [cuts2, List.map_cons, List.map_map, Area.tripOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := h
    refine part1 (effs2 (j :: js)) _ ?_ root m E pend (fun m0 => Needs2 m0 (j :: js)) (fun h => Needs2.after h) h1 (fun {x c m0} hx f n => ?_) hx f n
    · simp only [effs2, List.map_cons, List.map_map]; rfl
    generalize (A.tripRes hints root m _ E pend).2 = bs at hx h2 h3 h4
    by_cases e : x.pc = j.2.1.cut.pc
    · have hn : x ∈ bs.filter (·.pc == j.2.1.cut.pc) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 e⟩
      refine (j.2.1.sound e (List.all_eq_true.1 h2 x hn) f (n.2 _ (Follow.Still.refl _ _)).1).bind ?_
      rintro c1 ⟨⟨y, hy, g⟩, eff, same⟩
      have hm := List.mem_flatMap.2 ⟨x, hn, hy⟩
      have h3 : ∃ E' pend', y ∈ E' ∧ A.tripOk hints last (some j.2.1.cut.root) j.2.2 (cuts2 js) E' pend' = true := by
        split at h3
        · exact ⟨[y], [], List.mem_singleton.2 rfl, List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ h3).1 y hm⟩
        · exact ⟨_, _, hm, h3⟩
      obtain ⟨E', pend', hm, h3⟩ := h3
      refine (ih _ _ _ _ h3 (.inl ⟨hm, rfl⟩) g ((n.2 _ (Follow.Still.refl _ _)).2 _ eff)).mono fun c2 d => ?_
      cases d with
      | done a b d e s t => exact .done a b d e (fun i hi => (s i hi).trans (same i hi)) (.inr (.inr ⟨_, _, Follow.Still.refl _ _, eff, t⟩))
      | fit l a b s t => exact .fit l a b (fun i hi => (s i hi).trans (same i hi)) (.inr (.inr ⟨_, _, Follow.Still.refl _ _, eff, t⟩))
    · have hn : x ∈ bs.filter (·.pc != j.2.1.cut.pc) := List.mem_filter.2 ⟨hx, by simpa using e⟩
      have o : j.1 = .opt := h4.resolve_right fun h => by rw [List.isEmpty_iff.1 h] at hn; exact absurd hn List.not_mem_nil
      have h3 : ∃ E', A.tripOk hints last (some j.2.1.cut.root) j.2.2 (cuts2 js) E' (bs.filter (·.pc != j.2.1.cut.pc)) = true := by
        split at h3
        · refine ⟨[], (Bool.or_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h3).2).resolve_left fun h => ?_⟩
          rw [List.isEmpty_iff.1 h] at hn; exact absurd hn List.not_mem_nil
        · exact ⟨_, h3⟩
      obtain ⟨E', h3⟩ := h3
      refine (ih _ _ _ _ h3 (.inr hn) f (n.1 o)).mono fun c2 d => ?_
      cases d with
      | done a b d e s t => exact .done a b d e s (.inl ⟨o, t⟩)
      | fit l a b s t => exact .fit l a b s (.inl ⟨o, t⟩)

#print axioms Area.trip
end Smb.Level.Play

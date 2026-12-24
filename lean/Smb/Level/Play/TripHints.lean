import Smb.Level.Play.Trip

/-!
# A frame checked in pieces, with hints for each piece

`Area.tripOkH` is `Area.tripOk`, but piece `n` (counted from the start box, by the cuts passed) is solved with `hints n`. Hints say only how the table is computed, so the theorem is the same (`Area.tripH`, `Area.trip`'s proof).
Use it where a hint that one piece needs makes another fail or slow.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The parts from `E` on, as in `Area.tripOk`; the next one is number `n`. -/
def Area.tripOkH (A : Area) (hints : Nat → String) (last : Option (UInt16 × List Box)) :
    Nat → Option UInt8 → Follow → List (Kind × Cut × Follow) → List Box → List Box → Bool
  | n, root, m, [], E, pend =>
    let r := A.tripRes (hints n) root m (waits (last.map (·.1)) []) E pend
    r.1 && r.2.all fun b => match last with
      | none => false
      | some l => l.2.any (Box.le A.G b)
  | n, root, m, j :: js, E, pend =>
    let r := A.tripRes (hints n) root m (waits (last.map (·.1)) ((j :: js).map fun j => (j.1, j.2.1.pc))) E pend
    let now := r.2.filter (·.pc == j.2.1.pc)
    let rest := r.2.filter (·.pc != j.2.1.pc)
    r.1 && now.all j.2.1.pre && (j.1 == .opt || rest.isEmpty) &&
      if j.1 == .each || j.2.2.solo then ((now.flatMap j.2.1.after).all fun b => A.tripOkH hints last (n + 1) (some j.2.1.root) j.2.2 js [b] []) &&
        (rest.isEmpty || A.tripOkH hints last (n + 1) (some j.2.1.root) j.2.2 js [] rest)
      else A.tripOkH hints last (n + 1) (some j.2.1.root) j.2.2 js (now.flatMap j.2.1.after) rest

/-- **The parts make up the region**, as `Area.trip`. -/
theorem Area.tripH {A : Area} {hints : Nat → String} {last : Option (UInt16 × List Box)} (hl : A.limitsOk = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) :
    ∀ (js : List (Station A)) (n : Nat) (root : Option UInt8) (m : Follow) (E pend : List Box), A.tripOkH hints last n root m (cuts2 js) E pend = true →
      ∀ {x : Box} {c : Plan.Core} {m0 : Follow}, (x ∈ E ∧ m0 = m ∨ x ∈ pend) → A.Fit x c → Needs2 m0 js c.p.ram →
        Thru A.spec V c (A.Trips last m0 (effs2 js) c.p.ram) := by
  have part1 (hints : String) (es : List (Kind × (Ram → Ram → Prop) × Follow)) (ks : List (Kind × UInt16)) (hk : ks.map (·.1) = es.map (·.1))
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
    intro i root m E pend h x c m0 hx f n
    simp only [cuts2, List.map_nil, Area.tripOkH, Bool.and_eq_true, List.all_eq_true] at h
    refine part1 (hints i) [] [] rfl root m E pend (fun _ _ => True) (fun _ _ => trivial) h.1 (fun {x c m0} hx f _ => ?_) hx f trivial
    have k := h.2 x hx
    cases last with
    | none => cases k
    | some l =>
      obtain ⟨y, hy, k⟩ := List.any_eq_true.1 k
      exact Thru.here f.hold.bad (f.mem.quiet hl) (.fit l rfl ⟨y, hy, Fit.le k f⟩ (fun _ _ => rfl) ⟨rfl, .refl _ _⟩)
  | cons j js ih =>
    intro i root m E pend h x c m0 hx f n
    simp only [cuts2, List.map_cons, List.map_map, Area.tripOkH, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := h
    refine part1 (hints i) (effs2 (j :: js)) _ ?_ root m E pend (fun m0 => Needs2 m0 (j :: js)) (fun h => Needs2.after h) h1 (fun {x c m0} hx f n => ?_) hx f n
    · simp only [effs2, List.map_cons, List.map_map]; rfl
    generalize (A.tripRes (hints i) root m _ E pend).2 = bs at hx h2 h3 h4
    by_cases e : x.pc = j.2.1.cut.pc
    · have hn : x ∈ bs.filter (·.pc == j.2.1.cut.pc) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 e⟩
      refine (j.2.1.sound e (List.all_eq_true.1 h2 x hn) f (n.2 _ (Follow.Still.refl _ _)).1).bind ?_
      rintro c1 ⟨⟨y, hy, g⟩, eff, same⟩
      have hm := List.mem_flatMap.2 ⟨x, hn, hy⟩
      have h3 : ∃ E' pend', y ∈ E' ∧ A.tripOkH hints last (i + 1) (some j.2.1.cut.root) j.2.2 (cuts2 js) E' pend' = true := by
        split at h3
        · exact ⟨[y], [], List.mem_singleton.2 rfl, List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ h3).1 y hm⟩
        · exact ⟨_, _, hm, h3⟩
      obtain ⟨E', pend', hm, h3⟩ := h3
      refine (ih _ _ _ _ _ h3 (.inl ⟨hm, rfl⟩) g ((n.2 _ (Follow.Still.refl _ _)).2 _ eff)).mono fun c2 d => ?_
      cases d with
      | done a b d e s t => exact .done a b d e (fun i hi => (s i hi).trans (same i hi)) (.inr (.inr ⟨_, _, Follow.Still.refl _ _, eff, t⟩))
      | fit l a b s t => exact .fit l a b (fun i hi => (s i hi).trans (same i hi)) (.inr (.inr ⟨_, _, Follow.Still.refl _ _, eff, t⟩))
    · have hn : x ∈ bs.filter (·.pc != j.2.1.cut.pc) := List.mem_filter.2 ⟨hx, by simpa using e⟩
      have o : j.1 = .opt := h4.resolve_right fun h => by rw [List.isEmpty_iff.1 h] at hn; exact absurd hn List.not_mem_nil
      have h3 : ∃ E', A.tripOkH hints last (i + 1) (some j.2.1.cut.root) j.2.2 (cuts2 js) E' (bs.filter (·.pc != j.2.1.cut.pc)) = true := by
        split at h3
        · refine ⟨[], (Bool.or_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h3).2).resolve_left fun h => ?_⟩
          rw [List.isEmpty_iff.1 h] at hn; exact absurd hn List.not_mem_nil
        · exact ⟨_, h3⟩
      obtain ⟨E', h3⟩ := h3
      refine (ih _ _ _ _ _ h3 (.inr hn) f (n.1 o)).mono fun c2 d => ?_
      cases d with
      | done a b d e s t => exact .done a b d e s (.inl ⟨o, t⟩)
      | fit l a b s t => exact .fit l a b s (.inl ⟨o, t⟩)

#print axioms Area.tripH
end Smb.Level.Play

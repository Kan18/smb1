import Smb.Level.Surface.LateMid

/-! # The slots of `late`, and what the checks of its stretches say as runs -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The facts `l` hold. -/
def Has (l : Cells) (r : Ram) : Prop := ∀ d ∈ l, d.2.mem (r d.1) = true

theorem Has.app {l l' : Cells} {r : Ram} (h : Has l r) (h' : Has l' r) : Has (l ++ l') r := fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)
theorem Has.left {l l' : Cells} {r : Ram} (h : Has (l ++ l') r) : Has l r := fun d hd => h d (List.mem_append_left _ hd)
theorem Has.right {l l' : Cells} {r : Ram} (h : Has (l ++ l') r) : Has l' r := fun d hd => h d (List.mem_append_right _ hd)
theorem Has.same {l : Cells} {r r' : Ram} (h : Has l r) (e : ∀ d ∈ l, r' d.1 = r d.1) : Has l r' := fun d hd => by rw [e d hd]; exact h d hd
theorem Has.sort {l : Cells} {r : Ram} (h : Has l r) : Has (sorted l) r := fun d hd => h d (mem_sorted hd)

/-- No address of `l` is there twice with different facts. -/
def plain (l : Cells) : Bool := l.all fun d => (sorted l).any fun e => e.1 == d.1 && e.2.sub d.2
theorem Has.unsort {l : Cells} {r : Ram} (h : Has (sorted l) r) (p : plain l = true) : Has l r := fun d hd => by
  obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 p d hd)
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  rw [← k.1]; exact VS.sub_sound k.2 (h e he)

/-- At `pc` with the stack at `s`, in the area, with X in `x`. -/
structure Here (pc : UInt16) (s : UInt8) (x : VS) (c : Plan.Core) : Prop where
  here : At pc s c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : late.Mem c.p.ram
  x : x.mem c.p.regs.x = true

theorem Here.fit {pc : UInt16} {s : UInt8} {x : VS} {c : Plan.Core} {l : Cells} (h : Here pc s x c) (k : Has l c.p.ram) :
    late.Fit { extEntry pc s with x := x, cells := l } c :=
  ⟨h.here.code, h.here.nmiOff, ⟨h.here.pc, h.here.sp, rfl, h.x, rfl, flags_mem _ h.flags, h.here.i, h.here.bad, k, h.mem.glob, fun _ _ => rfl⟩, h.mem⟩

theorem Here.of_fit {pc : UInt16} {s : UInt8} {x : VS} {c : Plan.Core} {l : Cells} (f : late.Fit { extEntry pc s with x := x, cells := l } c) :
    Here pc s x c ∧ Has l c.p.ram :=
  ⟨⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.mem, f.hold.x⟩, f.hold.cells⟩

theorem allBut_kept {kept : List UInt16} {a : UInt16} (h : a ∈ kept) : inRanges (allBut kept) a = false := by
  rw [Bool.eq_false_iff]
  intro e
  simp only [inRanges, allBut, List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨p, ⟨b, _, hb⟩, h1, h2⟩ := e
  split at hb
  · cases hb
  · rename_i hk
    obtain rfl := Option.some.inj hb
    have : b = a := UInt16.le_antisymm h1 h2
    subst this
    exact hk (by simpa using h)

/-- A stretch that keeps the cells `kept`. -/
theorem across {hints : String} {x : VS} {pc e : UInt16} {s : UInt8} {kept : List UInt16} {cs : List Case}
    (hp : late.familiesOk hints x pc e s (famOf kept cs) = true) (hk : kept.all (· < 0x800) = true) {q : Case} (hq : q ∈ cs) {c : Plan.Core}
    (h : Here pc s x c) (pre : Has q.pre c.p.ram) :
    Thru late.spec V c fun c' => Here e s x c' ∧ (∃ l ∈ q.posts, Has l c'.p.ram) ∧ ∀ a ∈ kept, c'.p.ram a = c.p.ram a := by
  have hF : (⟨allBut kept, cs⟩ : Family) ∈ famOf kept cs := by unfold famOf; exact List.mem_cons_self
  have hw : ∀ a ∈ kept, inRanges (allBut kept) a = false := fun a ha => allBut_kept ha
  generalize allBut kept = w at hF hw
  refine (Area.did hp hF hq h.here h.flags h.x pre h.mem).mono ?_
  rintro c' ⟨a, hx, l, hl, post⟩
  exact ⟨⟨a.here, a.flags, a.mem, hx⟩, ⟨l, hl, post⟩, fun i hi =>
    a.same i (of_decide_eq_true (List.all_eq_true.1 hk i hi)) (hw i hi)⟩

/-- A short way without cuts, to one box. -/
theorem way {hints : String} {pc e : UInt16} {s s' : UInt8} {x x' : VS} {l l' : Cells} {m : Follow}
    (hp : late.tripOk hints (some (e, [{ extEntry e s' with x := x', cells := sorted l' }])) none m []
      [{ extEntry pc s with x := x, cells := sorted l }] [] = true) {c : Plan.Core} (h : Here pc s x c) (k : Has l c.p.ram) :
    Thru late.spec V c fun c' => Here e s' x' c' ∧ Has (sorted l') c'.p.ram ∧ (∀ a ∈ m.held, c'.p.ram a = c.p.ram a) ∧
      ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.fit k.sort) trivial).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨h1, h2⟩ := Here.of_fit f
    exact ⟨h1, h2, t.2.1, same⟩

/-! ## The classes of the slots -/

/-- The slots 0 and 1, after `n` movements. -/
inductive Walker (n : Nat) (r : Ram) (k : Foe) : Prop
  | off (h : Has (offC k) r)
  | flag (h : Has (flagC k) r)
  | dead (h : Has (deadC k) r)
  | live (h : Has (liveC k) r) (p : Strolled n r k)

/-- The sixth slot: empty, or a power-up, the flagpole's flag or the star flag. -/
def itemK : Cells := [(0x1B, .set [0x2E, 0x30, 0x31])]

/-- The slots after `n0` movements of slot 0 and `n1` of slot 1. -/
structure Herd (n0 n1 : Nat) (r : Ram) : Prop where
  zero : Walker n0 r 0
  one : Walker n1 r 1
  rest : ∀ k ∈ ([2, 3, 4] : List Foe), Has (offC k) r ∨ Has (flagC k) r
  six : Has (offC 5) r ∨ Has itemK r

theorem Strolled.same {n : Nat} {r r' : Ram} {k : Foe} (h : Strolled n r k) (e : ∀ a ∈ placeOf k, r' a = r a) : Strolled n r' k := by
  have : foeFine r' k = foeFine r k := by
    simp only [placeOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
    obtain ⟨e1, e2, e3⟩ := e
    simp only [foeFine, foeSpot, e1, e2, e3]
  exact ⟨by rw [this]; exact h.low, by rw [this]; exact h.high⟩

/-- A slot of which nothing has changed. -/
theorem Walker.same {n : Nat} {r r' : Ram} {k : Foe} (h : Walker n r k) (e : ∀ a ∈ wholeOf k, r' a = r a) : Walker n r' k := by
  have sub {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ wholeOf k) (h : Has l r) : Has l r' := h.same fun d hd => e _ (hl d hd)
  cases h with
  | off h => exact .off (sub (by simp [offC, wholeOf]) h)
  | flag h => exact .flag (sub (by simp [flagC, wholeOf]) h)
  | dead h => exact .dead (sub (by simp [deadC, wholeOf]) h)
  | live h p => exact .live (sub (by simp [liveC, wholeOf]) h) (p.same fun a ha => e a (by simp [placeOf] at ha; rcases ha with rfl | rfl | rfl <;> simp [wholeOf]))

/-- The slots 2 to 5 hang on their flags and kinds only. -/
theorem Herd.looks {n0 n1 m0 m1 : Nat} {r r' : Ram} (h : Herd n0 n1 r) (e : ∀ a ∈ looks, r' a = r a) (z : Walker m0 r' 0) (o : Walker m1 r' 1) :
    Herd m0 m1 r' := by
  refine ⟨z, o, fun k hk => ?_, ?_⟩
  · have e' : r' k.on = r k.on ∧ r' k.kind = r k.kind := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact ⟨e _ (by decide), e _ (by decide)⟩
    exact (h.rest k hk).imp (fun h => h.same (by simp [offC, e'.1])) (fun h => h.same (by simp [flagC, e'.1, e'.2]))
  · exact h.six.imp (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide))
      (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide))

#print axioms across
#print axioms way
#print axioms Herd.looks
end Smb.Level.Surface

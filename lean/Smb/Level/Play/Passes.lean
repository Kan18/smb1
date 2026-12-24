import Smb.Level.Play.Trip

/-!
# A stretch of a frame that is checked in pieces, as one cut

`Area.Passes m E L`: from the boxes `E` the program gets to the boxes `L`, and `m` holds on the way. `Area.passes`: a check `Area.tripOk` without cuts gives it. `Passes.trans`: one behind the other,
so each piece can be checked in a module of its own. `Passes.joint`: the whole stretch as a cut.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

variable {A : Area} {m : Follow} {E L M : List Box}

structure Area.Passes (A : Area) (m : Follow) (E L : List Box) : Prop where
  run : ∀ {c : Plan.Core}, (∃ x ∈ E, A.Fit x c) → Thru A.spec V c fun c' => (∃ y ∈ L, A.Fit y c') ∧ m.Still c.p.ram c'.p.ram ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a

theorem Area.passes {hints : String} {pc : UInt16} {root : Option UInt8} (hl : A.limitsOk = true) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!)
    (ok : A.tripOk hints (some (pc, L)) root m [] E [] = true) : A.Passes m E L := .mk fun ⟨_, hx, f⟩ =>
  (Area.trip hl ext [] root m E [] ok (.inl ⟨hx, rfl⟩) f trivial).mono fun c' t => by
    cases t with
    | done _ _ _ _ _ t => exact absurd t.1 (by simp)
    | fit l e box same t => obtain rfl := Option.some.inj e; exact ⟨box, t.2, same⟩

theorem Area.Passes.trans (h : A.Passes m E L) (k : A.Passes m L M) : A.Passes m E M := .mk fun f =>
  (h.run f).bind fun _ ⟨b, s, sv⟩ => (k.run b).mono fun _ ⟨b', s', sv'⟩ => ⟨b', s.trans s', fun a ha => (sv' a ha).trans (sv a ha)⟩

/-- The stretch as a cut at `pc`. -/
def Area.passCut (A : Area) (pc : UInt16) (E L : List Box) : Cut where
  pc := pc
  pre b := E.any (Box.le A.G b)
  after _ := L

def Area.Passes.joint (h : A.Passes m E L) (pc : UInt16) : Joint A where
  cut := A.passCut pc E L
  eff := m.Still
  sound := by
    intro x c _ hpre f _
    obtain ⟨y, hy, le⟩ := List.any_eq_true.1 hpre
    exact h.run ⟨y, hy, Fit.le le f⟩

/-- What a stretch keeps, the way around it does not have to know. -/
theorem Trip.skip {g e : Bool} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram} (t : Trip g e m ((.must, m.Still, m) :: es) r r') : Trip g e m es r r' := by
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · cases t.1
  · cases t.1
  · exact t.after (s.trans k)

#print axioms Area.passes
#print axioms Area.Passes.joint
end Smb.Level.Play

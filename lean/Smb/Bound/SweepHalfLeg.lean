import Smb.Bound.SweepHalfAll
import Smb.Bound.SweepRun
import Smb.Level.Play.Frame
import Smb.Level.Surface.Walk

/-!
# From the masks of the load at the halfway page to a leg

As `SweepRoomLeg` (which cannot be imported together with `SweepReloadLeg`: both families have an `Arrived`), for the masks of `SweepHalfMasks`: a handler run from one of them is safe and returns into another, or into the
first normal control, a state that fits `HalfLoad.arrival` and satisfies `walkReady`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Surface

/-- `walk`, for either halfway page of the other player. -/
def _root_.Smb.Level.Surface.openWalk : Area := { walk with G := paint walk.G otherHalf }

/-- Before control. -/
def hatching : Area := { openWalk with G := paint openWalk.G hatchCells, ext := #[], ev := [3] }

theorem hatching_hear : hearOk hatching frameHints = true := by native_decide

private theorem area_door (t : String) : door t = ⟨(Area.ofText t).G, (Area.ofText t).rels, (Area.ofText t).world, (Area.ofText t).level⟩ := rfl

section
attribute [local irreducible] paint Area.ofText walkText otherHalf hatchCells
theorem walk_door : walkDoor = ⟨openWalk.G, openWalk.rels, openWalk.world, openWalk.level⟩ := by
  unfold walkDoor
  rw [area_door]
  rfl
theorem hatching_door : hatchDoor = ⟨hatching.G, hatching.rels, hatching.world, hatching.level⟩ := by
  unfold hatchDoor
  rw [walk_door]
  rfl
end

/-- **The first normal control after a load at the halfway page.** `HalfLoad.arrival` gives nearly every cell of the level exactly. The
condition of play is stated for a smaller mask, because relations tie cells that `arrival` leaves apart. -/
structure HalfRestart (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits HalfLoad.arrival c.p
  ready : ∃ s, Fits s c.p ∧ walkReady s = true

theorem pays_half {rows : List Ranked} {d n : Nat} {m : Mark} (h : paysHalf HalfLoad.arrival rows d m = true) {c : Plan.Core}
    (code : Code cart c.p) (al : Aligned c) (fit : Fits (entry m.node.g) c.p) (cost : m.seen = true → n = 2) (pos : 0 < n) :
    (d ≤ n ∧ HalfRestart c) ∨ On rows (d - n) c := by
  have le : (if m.seen then 2 else 1) ≤ n := by
    cases e : m.seen
    · exact pos
    · rw [cost e]; exact Nat.le_refl 2
  simp only [paysHalf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize (if m.seen then 2 else 1) = k at h le
  rcases h with ⟨⟨hd, w⟩, z⟩ | h
  · simp only [inside, Bool.and_eq_true] at z
    exact .inl ⟨Nat.le_trans hd le, code, al, fit.mono z.2, _, fit, w⟩
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    obtain ⟨r, hr, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, inside] at z
    exact .inr ⟨code, al, r, hr, by omega, f.mono z.2.2⟩

/-- **One handler run from a mask.** -/
theorem hatch_run {rows : List Ranked} {r : Ranked} (ok : halfRowOk HalfLoad.arrival rows r = true) {c : Plan.Core}
    (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (r.1 ≤ n ∧ HalfRestart d) ∨ On rows (r.1 - n) d := by
  unfold halfRowOk at ok
  split at ok
  · simp only [hatchOk, Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => paysHalf HalfLoad.arrival rows r.1 m = true)
      (U := fun u => sweeps (paysHalf HalfLoad.arrival rows r.1) playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · refine ⟨run.1, fun n d t => ?_⟩
      obtain ⟨m, hm, cost, code', fit', al'⟩ := run.2 n d t
      exact pays_half hm code' al' fit' cost t.pos
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [hatching_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        exact (hear hatching_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, by rw [hatching_door] at next; exact next, hx.fits size f.glob⟩
  · obtain ⟨chk, post⟩ := sweeps_check ok
    constructor
    · intro δ _ t e k inside _
      subst e
      obtain ⟨safe, quiet, reg, _⟩ := handlerWith chk t code fit k inside
      exact ⟨safe, reg, quiet⟩
    · rintro n d ⟨δ, _, t, k, rfl, done, _, rfl, price⟩
      obtain ⟨_, _, _, ret⟩ := handlerWith chk t code fit k done.1
      obtain ⟨m, b⟩ := ret done.2
      refine pays_half (post m b.mem) b.code b.aligned b.fit (fun h => ?_) (by omega)
      rcases price with x | x
      · exact (x.2 (b.price h)).elim
      · exact x.1

/-- **The load as a leg.** From a mask of rank `d`, whatever is pressed and however long it takes, every handler run is safe
until normal control, and that is at least `d` charges away. -/
theorem half_leg (T b : Nat) : Leg pipeSpec T (fun q c => On HalfLoad.rows (b - q) c) fun q c => b ≤ q ∧ HalfRestart c := by
  have go {q : Nat} {c : Plan.Core} (h : On HalfLoad.rows (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On HalfLoad.rows (b - (q + n)) d ∨ (b ≤ q + n ∧ HalfRestart d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := hatch_run (List.all_eq_true.1 HalfLoad.valid r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
    · exact .inr ⟨by omega, y⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

#print axioms half_leg
end Smb.Bound.Sweep

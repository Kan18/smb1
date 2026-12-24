import Smb.Bound.SweepRiseAll
import Smb.Bound.SweepRoomLeg
import Smb.Level.Surface.Walk

/-!
# From the masks of the way up the exit pipe to a leg

As `SweepRoomLeg`, for the masks of `SweepRiseMasks`: a handler run from one of them is safe and returns into another, or into a
state that fits `Rise.arrival`, the first control on the surface. He keeps his size and status.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Surface

/-- The surface before control, with either halfway page. -/
def rising : Area := { walk with G := paint (paint walk.G halfway) bornCells, ext := #[], ev := [3] }

theorem rising_hear : hearOk rising frameHints = true := by native_decide

section
attribute [local irreducible] paint halfway bornCells Area.ofText Smb.Level.Surface.walkText
theorem rising_door : riseDoor = ⟨rising.G, rising.rels, rising.world, rising.level⟩ := by
  unfold riseDoor surfaceDoor
  rw [door_area]
  rfl
end

/-- **One handler run from a mask.** -/
theorem rise_run {fin : Node} {rows : List Ranked} {r : Ranked} (ok : riseRowOk fin rows r = true) {c : Plan.Core}
    (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (r.1 ≤ n ∧ RoomArrived fin d) ∨ On rows (r.1 - n) d := by
  unfold riseRowOk at ok
  split at ok
  · simp only [climbOk, Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => paysRoom fin rows r.1 m = true)
      (U := fun u => sweeps (paysRoom fin rows r.1) playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · refine ⟨run.1, fun n d t => ?_⟩
      obtain ⟨m, hm, cost, code', fit', al'⟩ := run.2 n d t
      exact pays_room hm code' al' fit' cost t.pos
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [rising_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        refine (hear rising_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, ?_⟩
        rw [rising_door]; exact hx.fits size f.glob
  · obtain ⟨chk, post⟩ := sweeps_check ok
    constructor
    · intro δ _ t e k inside _
      subst e
      obtain ⟨safe, quiet, reg, _⟩ := handlerWith chk t code fit k inside
      exact ⟨safe, reg, quiet⟩
    · rintro n d ⟨δ, _, t, k, rfl, done, _, rfl, price⟩
      obtain ⟨_, _, _, ret⟩ := handlerWith chk t code fit k done.1
      obtain ⟨m, b⟩ := ret done.2
      refine pays_room (post m b.mem) b.code b.aligned b.fit (fun h => ?_) (by omega)
      rcases price with x | x
      · exact (x.2 (b.price h)).elim
      · exact x.1

/-- **The load and the way up as a leg.** From a mask of rank `d`, whatever is pressed and however long it takes, every handler run
is safe until control on the surface, and that is at least `d` charges away. -/
theorem climb_leg {v w : UInt8} (hv : v < 2) (hw : w < 3) (T b : Nat) :
    Leg pipeSpec T (fun q c => On (sizedRows v w Rise.base) (b - q) c) fun q c => b ≤ q ∧ RoomArrived (sized v w Rise.arrival) c := by
  have ok := (Rise.valid hv hw).2
  have go {q : Nat} {c : Plan.Core} (h : On (sizedRows v w Rise.base) (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On (sizedRows v w Rise.base) (b - (q + n)) d ∨ (b ≤ q + n ∧ RoomArrived (sized v w Rise.arrival) d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := rise_run (List.all_eq_true.1 ok r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
    · exact .inr ⟨by omega, y⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

#print axioms climb_leg
end Smb.Bound.Sweep

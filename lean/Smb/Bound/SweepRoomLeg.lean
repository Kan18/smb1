import Smb.Bound.SweepRoomAll
import Smb.Bound.SweepRun
import Smb.Level.Play.Room

/-!
# From the masks of the room load to a leg

As `SweepReloadLeg`, for the masks of `SweepRoomMasks`: a handler run from one of them is safe and returns into another, or into
a state that fits `RoomLoad.arrival`, the first normal control in the room. He keeps his size and status (`$754`, `$756`).
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- The bonus room with any values in the cells of `roomFree`. -/
def _root_.Smb.Level.Play.openRoom : Area := { room with G := paint room.G (forget roomFree) }

/-- Before control. -/
def falling : Area := muted openRoom [0, 7]

theorem falling_hear : hearOk falling frameHints = true := by native_decide

theorem door_area (t : String) : door t = ⟨(Area.ofText t).G, (Area.ofText t).rels, (Area.ofText t).world, (Area.ofText t).level⟩ := rfl

section
attribute [local irreducible] paint forget roomFree Area.ofText Smb.Level.Play.roomText
theorem falling_door : fallDoor = ⟨falling.G, falling.rels, falling.world, falling.level⟩ := by
  unfold fallDoor openDoor
  rw [door_area]
  rfl
end

/-- The state fits `fin`. -/
structure RoomArrived (fin : Node) (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits fin c.p

theorem Fits.sized {n : Node} {p : Plain} (h : Fits n p) {v w : UInt8} (hv : p.ram 0x754 = v) (hw : p.ram 0x756 = w) :
    Fits (Sweep.sized v w n) p := by
  refine ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, h.cells, fun a => ?_, h.frame⟩
  refine paint_mem (fun t ht => ?_) fun _ => h.glob a
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [VS.mem, hv]
  · simp [VS.mem, hw]

theorem pays_room {fin : Node} {rows : List Ranked} {d n : Nat} {m : Mark} (h : paysRoom fin rows d m = true) {c : Plan.Core}
    (code : Code cart c.p) (al : Aligned c) (fit : Fits (entry m.node.g) c.p) (cost : m.seen = true → n = 2) (pos : 0 < n) :
    (d ≤ n ∧ RoomArrived fin c) ∨ On rows (d - n) c := by
  have le : (if m.seen then 2 else 1) ≤ n := by
    cases e : m.seen
    · exact pos
    · rw [cost e]; exact Nat.le_refl 2
  simp only [paysRoom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize (if m.seen then 2 else 1) = k at h le
  rcases h with ⟨hd, z⟩ | h
  · simp only [inside, Bool.and_eq_true] at z
    exact .inl ⟨Nat.le_trans hd le, code, al, fit.mono z.2⟩
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    obtain ⟨r, hr, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, inside] at z
    exact .inr ⟨code, al, r, hr, by omega, f.mono z.2.2⟩

/-- **One handler run from a mask.** -/
theorem fall_run {fin : Node} {rows : List Ranked} {r : Ranked} (ok : roomRowOk fin rows r = true) {c : Plan.Core}
    (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (r.1 ≤ n ∧ RoomArrived fin d) ∨ On rows (r.1 - n) d := by
  unfold roomRowOk at ok
  split at ok
  · simp only [fallOk, Bool.and_eq_true] at ok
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
        rw [falling_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        exact (hear falling_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, hx.fits size f.glob⟩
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

/-- The masks of the load for one size and status. -/
def fallRows (v w : UInt8) : List Ranked := RoomLoad.base.map fun r => (r.1, sized v w r.2)

/-- **The load as a leg.** From a mask of rank `d`, whatever is pressed and however long it takes, every handler run is safe
until control in the room, and that is at least `d` charges away. -/
theorem fall_leg {v w : UInt8} (hv : v < 2) (hw : w < 3) (T b : Nat) :
    Leg pipeSpec T (fun q c => On (fallRows v w) (b - q) c) fun q c => b ≤ q ∧ RoomArrived (sized v w RoomLoad.arrival) c := by
  have ok := (Bool.and_eq_true_iff.1 (RoomLoad.valid hv hw)).2
  have go {q : Nat} {c : Plan.Core} (h : On (fallRows v w) (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On (fallRows v w) (b - (q + n)) d ∨ (b ≤ q + n ∧ RoomArrived (sized v w RoomLoad.arrival) d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := fall_run (List.all_eq_true.1 ok r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
    · exact .inr ⟨by omega, y⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

#print axioms fall_leg
end Smb.Bound.Sweep

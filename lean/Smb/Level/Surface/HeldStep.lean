import Smb.Level.Surface.PoleFrame
import Smb.Exec.PoleEdgeOk

/-!
# A step in which the right edge of the screen may hold him

`Takes c y m b`: his routine from `c`, as `Round.Treads`, or the edge has held him: then he is at `m`, 1 to 4 pixels left of where his speed would have taken him, and his speed is 0, or with Left held
what it was. He was at most a pixel right of there. His height is what it is without the edge.

The collision behind it is that of any other step (`Lands`, `Falls`, `Topped`), and `Inv.takes`, `Takes.next`: it keeps the invariants of the paths by the pole. For `Round.Inv`, a set of places
and speeds, that is the check `edgeOk`, and only left of pixel 3165. `Holds.takes`: if he takes hold of the pole behind it, he is at `$A4` or higher up.
-/
/-- **The level's number**: pixel 3165, in 1/256 pixel. Left of it the edge holds him in the set of `edgeOk`. -/
local notation "reach" => 810240

namespace Smb.Level.Surface.Round
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleRight Smb.Level.Play
open Smb.Exec.PoleBase (Mode Way sv base push risesOn beside dir speedOkB bools speeds places)
open Smb.Bound.Opening33 (X stepX stopped)

theorem edge_facts {s : RS} (h : inSet hs s = true) (k : s.x ∈ keys) : lowHeld tb s = false ∧ ∀ t ∈ holds tb s, Good t := by
  have r := in_range h
  have c : closedHeld tb hs = true := by unfold hs tb; exact edge_ok
  unfold closedHeld at c
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 c s.q (List.mem_map.2 ⟨(s.q - 3146 * 16).toNat, List.mem_range.2 (by omega), by omega⟩)) s.x k) s.mode
    (by cases s.mode <;> decide)
  have e : (⟨s.q, s.x, s.mode⟩ : RS) = s := rfl
  simp only [e, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at this
  exact this

/-- **His routine, and perhaps the right edge.** -/
inductive Takes (c : Foot) (y : X) (m : Int) (b : AirS) : Prop
  | free (h : Treads c y m b)
  | held {z : X} {n : Int} (k : Int) (h : Treads c z n b) (e : y = z ∨ y = stopped z 0) (k1 : 1 ≤ k) (k4 : k ≤ 4) (p : m = n - 256 * k) (near : c.p / 256 - 1 ≤ m / 256)

theorem stopped_twice (z : X) (w : UInt8) : stopped (stopped z 0) w = stopped z w := rfl

theorem right_stopped (z : X) : rightOf (stopped z 0) = rightOf z := by
  have h := (stopped_md z 0).1
  unfold rightOf at h ⊢
  rw [← h]; rfl

/-- What the edge leaves of his speed cells. -/
theorem kept_or {y z : X} (e : y = z ∨ y = stopped z 0) : rightOf y = rightOf z ∧ (∀ w, stopped y w = stopped z w) ∧ ∃ keep : Bool, y.v = if keep then z.v else 0 := by
  rcases e with rfl | rfl
  · exact ⟨rfl, fun _ => rfl, true, rfl⟩
  · exact ⟨right_stopped z, stopped_twice z, false, rfl⟩

variable {c c' : Foot} {y : X} {m : Int} {b : AirS}

/-- Up and down it is his routine. -/
theorem Takes.treads (h : Takes c y m b) : ∃ z n, Treads c z n b := by
  cases h with
  | free h => exact ⟨_, _, h⟩
  | held _ h _ _ _ _ _ => exact ⟨_, _, h⟩

/-- At most 2.5 pixels to the right. -/
theorem Takes.most (ok : Sane c.x) (h : Takes c y m b) : m ≤ c.p + 640 := by
  cases h with
  | free h =>
    obtain ⟨r, e⟩ := treads_ran ok h
    have := sv_small r.speed; omega
  | held k h _ k1 _ p _ =>
    obtain ⟨r, e⟩ := treads_ran ok h
    have := sv_small r.speed; omega

/-- **`Inv` goes through it.** -/
theorem Inv.takes (inv : Inv c) (tk : Takes c y m b) (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) (left : m < reach) (l : Lands y m b c') : Inv c' := by
  cases tk with
  | free h => exact inv.step h side l
  | @held z n k mv e k1 k4 pm near =>
  obtain ⟨er, es, keep, ev⟩ := kept_or e
  obtain ⟨ran, em⟩ := treads_ran inv.1 mv
  have two (h : c'.x.v = y.v ∨ c'.x.v = 0) : c'.x.v = z.v ∨ c'.x.v = 0 := by
    rcases h with h | h
    · rw [h, ev]; cases keep
      · exact .inr rfl
      · exact .inl rfl
    · exact .inr h
  have xs : c'.x = stopped z c'.x.v := by rw [← es, ← l.speeds]
  have ok (h : c'.x.v = z.v ∨ c'.x.v = 0) : Sane c'.x := by rw [xs]; exact stopped_sane ran.speed ran.face ran.md h
  rcases u16_split b.p 0xA500 with hb | low5
  · have q := l.high hb
    exact ⟨ok (two q.2), .inl q.1⟩
  obtain ⟨t0, w, good, mem, fits⟩ := treads_way inv mv side low5
  obtain ⟨t, is, tt, tn⟩ := lands_is l fits low5
  obtain ⟨d1, d2, dv⟩ := l.far low5
  refine ⟨ok (two dv), .inr ⟨t, is, ?_⟩⟩
  have vs := sv_small ran.speed
  have q' : (seen c' t).q = c'.p / 16 := rfl
  have q0 : (seen c t0).q = c.p / 16 := rfl
  rcases good_cases good inv.1.key with g | g | g | ⟨_, g⟩ | ⟨g0, g⟩
  · obtain ⟨_, go⟩ := edge_facts g inv.1.key
    obtain ⟨a1, a2⟩ := in_range g
    rw [q0] at a1 a2
    have n1 : 3136 ≤ m / 256 := by omega
    have n2 : m / 256 < 3200 := by omega
    have pl := l.near low5 n1 n2
    rw [← fits.1, ← fits.2.1, ← fits.2.2.1, er, ev] at pl
    have et := tn n1 n2
    obtain ⟨p1, p2⟩ := pl
    have key (stop : Bool) (hs : c'.x.v = if (base (m / 256) w.low w.feet w.up (if keep then z.v else 0) (rightOf z)).2 || stop then 0 else (if keep then z.v else 0)) :
        Smb.Exec.PoleRight.held (seen c t0) (cells (ofX z), w) k keep stop = seen c' t := by
      have e1 : (seen c t0).q + sv (cells (ofX z)).v - 16 * k = m / 16 := by show c.p / 16 + sv z.v - 16 * k = _; omega
      have e2 : m / 16 / 16 = m / 256 := by omega
      have e3 : c'.p / 16 = m / 16 + 16 * (base (m / 256) w.low w.feet w.up (if keep then z.v else 0) (rightOf z)).1 := by omega
      unfold Smb.Exec.PoleRight.held
      simp only [e1, e2]
      show (⟨m / 16 + 16 * (base (m / 256) w.low w.feet w.up (if keep then z.v else 0) (rightOf z)).1,
        stoppedL (cells (ofX z)) (if (base (m / 256) w.low w.feet w.up (if keep then z.v else 0) (rightOf z)).2 || stop then 0 else (if keep then z.v else 0)),
        if w.up && !risesOn (m / 256) true then .falls else w.to⟩ : RS) = _
      rw [← hs, ← et, ← e3]
      have k : seen c' t = ⟨c'.p / 16, cells (ofX (stopped z c'.x.v)), t⟩ := by rw [← xs]; rfl
      rw [k]; rfl
    have mem' (stop : Bool) (hs : stop = true → keep = true) (h : Smb.Exec.PoleRight.held (seen c t0) (cells (ofX z), w) k keep stop = seen c' t) : seen c' t ∈ holds tb (seen c t0) := by
      refine List.mem_flatMap.2 ⟨_, mem, List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨?_, ?_⟩, ?_⟩⟩
      · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · show (decide ((seen c t0).q / 16 - 1 ≤ ((seen c t0).q + sv z.v) / 16 - k) && decide (((seen c t0).q + sv z.v) / 16 - k ≤ 3164)) = true
        rw [q0]; exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · rw [← h]; cases keep <;> cases stop <;> simp at hs ⊢
    rcases p2 with h | h
    · exact go _ (mem' false (by simp) (key false (by rw [h, Bool.or_false])))
    · cases keep with
      | true => exact go _ (mem' true (fun _ => rfl) (key true (by rw [h, Bool.or_true]; rfl)))
      | false => exact go _ (mem' false (by simp) (key false (by rw [h]; simp)))
  · have g : t0 = .f2 := g
    subst g; exact absurd mem (List.not_mem_nil)
  · have g : t0 = .s2 := g
    subst g; exact absurd mem (List.not_mem_nil)
  · exact .inl (far_loose (by rw [q0] at g; rw [q']; omega))
  · have hw : w.to = .f2 ∨ w.to = .s2 := by
      rcases g0 with g0 | g0
      · have g0 : t0 = .f1 := g0
        subst g0
        obtain ⟨_, _, e⟩ := List.mem_map.1 mem
        exact .inl (by rw [← (Prod.mk.inj e).2])
      · have g0 : t0 = .s1 := g0
        subst g0
        obtain ⟨_, _, e⟩ := List.mem_map.1 mem
        exact .inr (by rw [← (Prod.mk.inj e).2])
    left
    rcases tt with tt | ⟨tt, _⟩
    · rcases hw with h | h <;> (rw [tt, h]; rfl)
    · rw [tt]
      refine beside_loose ?_ (.inr rfl)
      show beside (c'.p / 16) = true
      rw [q0] at g
      unfold beside
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- The second frame of a fast jump is the only one that rises at `$A5` to `$A7`. -/
theorem way_second {c : Foot} {t0 : Mode} {w : Way} {p : LX} (mem : (p, w) ∈ ways tb (seen c t0)) (wl : w.low = false) (wu : w.up = true) :
    t0 = .f1 ∧ p ∈ tb.2[keyNo (seen c t0).x]! := by
  cases t0 with
  | f1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; exact ⟨rfl, by rw [← (Prod.mk.inj e).1]; exact hp⟩
  | f2 => exact absurd mem List.not_mem_nil
  | s2 => exact absurd mem List.not_mem_nil
  | s1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by decide)
  | floor =>
    rcases List.mem_append.1 mem with k | k <;>
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 k; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by simp)
  | falls =>
    obtain ⟨p, hp, k⟩ := List.mem_flatMap.1 mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> (rw [k] at wu; exact absurd wu (by decide))

/-- **It does not take him to a low grab**, left of pixel 3165. -/
theorem Inv.no_grab_takes (inv : Inv c) (tk : Takes c y m b) (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) (left : m < reach) : ¬ LowGrab m b := by
  cases tk with
  | free h => exact inv.no_grab h side
  | @held z n k mv e k1 k4 pm near =>
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨ran, em⟩ := treads_ran inv.1 mv
  obtain ⟨t0, w, good, mem, f1', _, f3', _⟩ := treads_way inv mv side h1
  obtain ⟨rfl, air⟩ := way_second mem (f1'.trans (decide_eq_false fun x => u16_absurd h2 x)) (f3'.trans (decide_eq_true h3))
  have vs := sv_small ran.speed
  have q0 : (seen c .f1).q = c.p / 16 := rfl
  rcases good_cases good inv.1.key with g | g | g | ⟨g, _⟩ | ⟨_, g⟩
  · have f := (edge_facts g inv.1.key).1
    have : lowHeld tb (seen c .f1) = true := by
      unfold lowHeld
      have e : ((seen c .f1).q + sv (cells (ofX z)).v) / 16 - k = m / 256 := by show (c.p / 16 + sv z.v) / 16 - k = _; omega
      refine Bool.and_eq_true_iff.2 ⟨rfl, List.any_eq_true.2 ⟨_, air, List.any_eq_true.2 ⟨k, List.mem_filter.2 ⟨?_, ?_⟩, ?_⟩⟩⟩
      · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · rw [e, q0]; exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · rw [e]; unfold inReach
        rcases h4 with h | h | h | h <;> rw [h] <;> decide
    rw [this] at f; exact absurd f (by decide)
  · exact absurd g (by intro h; cases h)
  · exact absurd g (by intro h; cases h)
  · rcases g with g | g <;> exact absurd g (by intro h; cases h)
  · rw [q0] at g; omega

/-- **`Level` behind the collision.** -/
theorem level_lands {z : X} {n : Int} (l : Level c) (mv : Treads c z n b) (ld : Lands y m b c') (f : Falls c b c') (top : Topped c') : Level c' := by
  obtain ⟨_, _, fair⟩ := l.moved mv.moved
  refine ⟨?_, ?_, top, ?_⟩
  · cases f with
    | air h _ => rw [h]; exact fair
    | bump up _ h => rw [h]; exact fair.bump up
    | land _ h => rw [h]; exact fair.lands
  · intro z
    cases f with
    | air h k => rw [h, (k z).2]; exact l.row (k z).1
    | bump _ n _ => exact absurd z n
    | land _ h => rw [h]; exact row_land _
  · rcases u16_split b.p 0xA500 with h | h
    · exact .inl (u16_a5b (ld.high h).1)
    · rcases u16_split b.p 0xB000 with k | k
      · left
        by_cases d : b.w < 0x8000
        · rw [(ld.sinks h k d).2]; exact k
        · rcases (ld.rises h k (u16_dn d)).2 with e | e
          · rw [e]; exact k
          · rw [e.1]; exact k
      · have := ld.floor k
        exact .inr ⟨this.1, this.2.1, this.2.2.1⟩

/-- **The invariants of the paths go through it.** -/
theorem Takes.next (h : Inv c ∧ Level c) (tk : Takes c y m b) (left : m < reach) (ld : Lands y m b c') (f : Falls c b c') (top : Topped c') : Inv c' ∧ Level c' := by
  obtain ⟨z, n, mv⟩ := tk.treads
  exact ⟨h.1.takes tk (h.2.moved mv.moved).1 left ld, level_lands h.2 mv ld f top⟩

#print axioms Inv.takes
#print axioms Inv.no_grab_takes
#print axioms Takes.next
end Smb.Level.Surface.Round

namespace Smb.Level.Surface
open Smb.Model.Play Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play
open Smb.Bound.Opening33 (X stopped readX)

variable {c : Foot} {r : Ram} {y : X}

/-- `Site.near` for a step with the edge. -/
theorem Site.near_takes (inv : Round.Inv c ∧ Level c) (s : Site r) (tk : Round.Takes c y (placeR r) (airOf r)) : Ready r ∨ Above r := by
  obtain ⟨z, n, mv⟩ := tk.treads
  rcases u8_split (r 0xCE) 0xA0 with h | h
  · exact .inr ⟨s.high, s.page, s.x1, s.x3, h, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩
  · have deep : r 0xCE ≤ 0xB4 := cat_b5 _ _ (inv.2.moved mv.moved).2.1
    have dn : 0xB0 ≤ r 0xCE → r 0x9F < 0x80 := fun k => by
      have := floor_down inv.1 inv.2 mv (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact k)
      rw [← (cat_lt (r 0x9F) (r 0x433)).2.2.2]; exact this
    exact .inl ⟨s.low, s.page, s.x1, s.x2, h, deep, dn, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩

/-- **Where he takes hold of the pole, his height is at most `$A4`**: `Holds.high`, left of pixel 3165. -/
theorem Holds.takes (inv : Round.Inv c ∧ Level c) (s : Site r) (tk : Round.Takes c y (placeR r) (airOf r)) (left : placeR r < reach) (h : Holds r) : sideInput r 0xCE ≤ 0xA4 := by
  obtain ⟨z, n, mv⟩ := tk.treads
  rcases Site.near_takes inv s tk with a | a
  · rcases u8_split (sideInput r 0xCE) 0xA5 with l | l
    · exact under_a5 l
    · obtain ⟨k, g⟩ := h.grabs (.inl a) (from_a5 l)
      obtain ⟨same, top, up, x⟩ := low_grab g s.low s.page s.x1 s.x2 s.spring s.size s.crouch l
      rw [same] at l
      refine (inv.1.no_grab_takes tk (inv.2.moved mv.moved).1 left ⟨⟨?_, ?_⟩, ?_, pixel s.page x⟩).elim
      · show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact l
      · rcases u16_split (airOf r).p 0xA800 with k | k
        · exact k
        · exact (to_a7 top (by rw [← (cat_ge (r 0xCE) (r 0x416)).2.2.1]; exact k)).elim
      · show 0x8000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.2]; exact up
  · exact under_a0 a.beside.y

/-- **One collision behind it keeps the invariants.** -/
theorem collided_takes (inv : Round.Inv c ∧ Level c) (s : Site r) (hx : readX r = stopped y y.v) (tk : Round.Takes c y (placeR r) (airOf r)) (left : placeR r < reach) :
    Lands y (placeR r) (airOf r) (footOf (collided r)) ∧ Round.Inv (footOf (collided r)) ∧ Level (footOf (collided r)) := by
  have k : Lands y (placeR r) (airOf r) (footOf (collided r)) ∧ Falls c (airOf r) (footOf (collided r)) ∧ Topped (footOf (collided r)) := by
    rcases Site.near_takes inv s tk with a | a
    · exact collides a hx c
    · exact collides_above a hx c
  exact ⟨k.1, tk.next inv left k.1 k.2.1 k.2.2⟩

#print axioms Holds.takes
#print axioms collided_takes
end Smb.Level.Surface

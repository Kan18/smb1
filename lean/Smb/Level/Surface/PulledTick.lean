import Smb.Level.Surface.RoverFar
import Smb.Level.Surface.FairDeep
import Smb.Level.Surface.FairLater
import Smb.Level.Surface.CommonStart
import Smb.Level.Surface.BriskComes

/-!
# His gravities are those of a jump, once he has jumped

`$709` and `$70A` are set together by the start of a jump, to one of the pairs `pulls`; a fall makes `$709` the same as `$70A`, and nothing else in play touches them: no stomp, no block, no landing.

* `Jumped r`: the pair is in `pulls`. `Fresh r`: it is still what the area began with, `$70A` = `$28` (and `$709` = 0, or `$28` behind a fall). `Pulled`: one of the two.
* `pulled_tick`: a tick keeps `Jumped`, and it keeps `Pulled`. Nothing is asked of his place, of the screen's edge, of the map or of his size. A frozen frame keeps the two cells: `Pulled.same`.
* `Risen.pulled`: at the exit pipe he is `Fresh`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Falling (Midway Elsewhere Pausing Untouched Aloft Downed Collided vert idle flying playC stateC midC behindC goJ still_cells body_goes go_ok way_to collide_run held_in moves_clear untouched_held run_checked later_else)

variable {r r' : Ram} {c : Plan.Core} {n : Nat}

def Jumped (r : Ram) : Prop := (r 0x709, r 0x70A) ∈ FrontOf.pulls
/-- He has not jumped since the area began. -/
def Fresh (r : Ram) : Prop := r 0x70A = 0x28 ∧ (r 0x709 = 0 ∨ r 0x709 = 0x28)
def Pulled (r : Ram) : Prop := Jumped r ∨ Fresh r

theorem Jumped.same (h : Jumped r) (g : r' 0x709 = r 0x709) (d : r' 0x70A = r 0x70A) : Jumped r' := by unfold Jumped; rw [g, d]; exact h
theorem Pulled.same (h : Pulled r) (g : r' 0x709 = r 0x709) (d : r' 0x70A = r 0x70A) : Pulled r' := by unfold Pulled Jumped Fresh; rw [g, d]; exact h

/-- What is kept. -/
structure Pulls (r r' : Ram) : Prop where
  jumped : Jumped r → Jumped r'
  pulled : Pulled r → Pulled r'

theorem Pulls.of_same (g : r' 0x709 = r 0x709) (d : r' 0x70A = r 0x70A) : Pulls r r' := ⟨fun h => h.same g d, fun h => h.same g d⟩
theorem Pulls.trans {a b e : Ram} (h : Pulls a b) (k : Pulls b e) : Pulls a e := ⟨fun x => k.jumped (h.jumped x), fun x => k.pulled (h.pulled x)⟩

/-- **His routine.** -/
theorem go_pulls (h : Aloft r) (n : r 0x0E ≠ 0x0B) (z : r 0x70B = 0) (d : Fall.Dry r) (s : Play.Stepped r r') : Pulls r r' := by
  have g := s.agree ⟨h.state, Fall.walks d ⟨h.speed, h.state⟩ z⟩
  have a : airOf r' = airOf (moveRam r) := airOf_congr fun i hi => g i (by revert i; decide)
  have e1 : r' 0x709 = (airOf (moveRam r)).g := congrArg AirS.g a
  have e2 : r' 0x70A = (airOf (moveRam r)).d := congrArg AirS.d a
  rcases Falling.air_goes d n h.state with ⟨_, _, w⟩ | ⟨_, _, w⟩ | ⟨_, _, w⟩
  · exact .of_same (by rw [e1, w]; rfl) (by rw [e2, w]; rfl)
  · have j : Jumped r' := by unfold Jumped; rw [e1, e2, w]; exact FrontOf.leap_pull _ _
    exact ⟨fun _ => j, fun _ => .inl j⟩
  · have j (k : Jumped r) : Jumped r' := by unfold Jumped; rw [e1, e2]; exact FrontOf.way_pulls w k
    refine ⟨j, fun k => k.imp j fun ⟨k1, k2⟩ => ?_⟩
    unfold airWays at w
    obtain ⟨f, _, w⟩ := List.mem_map.1 w
    unfold Fresh
    rw [e1, e2, ← w]
    cases f
    · exact ⟨k1, k2⟩
    · exact ⟨k1, .inr k1⟩

/-- At the enemies. -/
structure Halves (n : Nat) (r : Ram) (d : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top d
  body : Has bodyC d.p.ram
  saved : ∀ a ∈ saved, d.p.ram a = r a
  herd : Herd n n d.p.ram
  how : (Falling.Midway d.p.ram ∧ Pulls r d.p.ram) ∨ Falling.Elsewhere d.p.ram

/-- **From the call of the game to the enemies**: `Falling.to_foes` with the gravities. -/
theorem pulls_foes (h : Here 0x8175 0xFB .top c) (m : Has midC c.p.ram) (S : Falling.Midway c.p.ram) (H : Herd n n c.p.ram) : Thru late.spec V c (Halves n c.p.ram) := by
  have M : Has (playC ++ midC) c.p.ram := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · simp only [playC, stateC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simpa [VS.mem] using S.play.mode
      · simpa [VS.mem] using S.play.freeze
      · simpa [VS.mem] using S.play.size
      · show (VS.set [0, 1, 2]).mem (c.p.ram 0x1D) = true
        rcases S.aloft.state with e | e | e <;> rw [e] <;> rfl
    · exact m d hd
  refine (body_goes (l := behindC) go_ok (by native_decide) (fun s hs r => by rw [List.mem_singleton.1 hs]; exact True.intro) (fun s hs => by rw [List.mem_singleton.1 hs]; simp) h M).bind
    fun d ⟨g, k, s, t⟩ => ?_
  obtain ⟨a, b, k1, k2, t⟩ := Trip.must t
  have f : Play.Stepped a b := k2
  have q := still_cells (l := vert ++ 0x1D :: Falling.clock) k1 (by native_decide)
  have t3 : ∀ i ∈ vert ++ Falling.clock, d.p.ram i = b i := still_cells t.2 (by native_decide)
  have qc : ∀ i ∈ Falling.clock, a i = c.p.ram i := fun i hi => q i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  have mv : ∀ i ∈ Falling.clock, b i = c.p.ram i := fun i hi => (clear_of (l := Falling.clock) f.same (by native_decide) i hi).trans (qc i hi)
  have ea : a 0x0E = 8 := (qc _ (by decide)).trans S.play.mode
  have za : a 0x70B = 0 := (qc _ (by decide)).trans S.play.size
  have Hd : Herd n n d.p.ram := by
    have H1 : Herd n n a := H.same fun i hi => k1.1 i (held_in (by simp) i (headKept_all hi))
    exact (H1.same (clear_of f.same moves_clear)).same fun i hi => t.2.1 i (held_in (by simp) i (headKept_all hi))
  have Ud : Untouched c.p.ram d.p.ram :=
    ((untouched_held fun i hi => k1.1 i (held_in (by simp) i hi)).trans (clear_of f.same (by native_decide))).trans (untouched_held fun i hi => t.2.1 i (held_in (by simp) i hi))
  have Aa : Aloft a := S.aloft.kept (fun i hi => q i (List.mem_append_left _ hi)) (.inl (q _ (by simp)))
  have R : Falling.Riding c.p.ram b := ⟨Aa.go (by rw [ea]; decide) za f.dry f, .inl ((mv _ (by decide)).trans S.play.mode), fun i hi => mv i (List.mem_cons_of_mem _ hi)⟩
  have P : Pulls c.p.ram d.p.ram := ((Pulls.of_same (q _ (by decide)) (q _ (by decide))).trans (go_pulls Aa (by rw [ea]; decide) za f.dry f)).trans
    (.of_same (t3 _ (by decide)) (t3 _ (by decide)))
  refine (collide_run run_checked g k).mono fun z ⟨g', k', s', C⟩ => ⟨g', k', fun a ha => (s' a ha).trans (s a ha), C.herd Hd, ?_⟩
  refine (C.riding (R.fly t.2)).imp (fun ⟨G, e8⟩ => ⟨?_, ?_⟩) id
  · have U : Untouched c.p.ram z.p.ram := Ud.trans C.untouched
    refine ⟨G.aloft, ⟨e8, (G.calm _ (by decide)).trans S.play.freeze, (G.calm _ (by decide)).trans S.play.size⟩, ?_⟩
    rw [G.calm 0x791 (by decide)]
    exact S.armed.imp id fun ⟨a, b, c⟩ => ⟨a, U.downed (.inl rfl) b, U.downed (.inr rfl) c⟩
  · have D := Falling.Collided.drops C e8
    exact P.trans (.of_same D.pull.1 D.pull.2)

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem pulls_body (hn : n ≤ 5000) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) : Thru late.spec [] c (late.Ran (fun r r' => r' 0x0E = 8 → Pulls r r') c.p.ram) := by
  refine (way_to h hf h2 S.play.freeze mm).bind fun d T => ?_
  rcases T with P | T
  · have e : ∀ a ∈ vert, d.p.ram a = c.p.ram a := still_cells P.still (by native_decide)
    exact Thru.here P.here.bad (P.mem.quiet late_limits) ⟨P.here, P.flags, P.mem, P.two, P.same, fun _ => .of_same (e _ (by decide)) (e _ (by decide))⟩
  have e {l : List UInt16} (hl : (l.all fun a => idle.held.contains a && a != 0x791) = true) : ∀ a ∈ l, d.p.ram a = c.p.ram a := fun a ha => by
    have := List.all_eq_true.1 hl a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at this
    exact T.same a this.1 this.2
  have hh := e (l := headKept.held) (by native_decide)
  have U : Untouched c.p.ram d.p.ram := untouched_held hh
  have ev := e (l := vert ++ [0x1D, 0x0E, 0x747, 0x70B]) (by native_decide)
  have M : Falling.Midway d.p.ram := by
    refine ⟨S.aloft.kept (fun i hi => ev i (List.mem_append_left _ hi)) (.inl (ev _ (by simp))),
      ⟨(ev _ (by simp)).trans S.play.mode, (ev _ (by simp)).trans S.play.freeze, (ev _ (by simp)).trans S.play.size⟩, ?_⟩
    rw [T.stomps]
    rcases S.quiet with q | q | ⟨q, a, b⟩
    · exact .inl (by rw [q]; rfl)
    · exact .inl (by rw [q]; rfl)
    · exact .inr ⟨by rw [q]; rfl, U.downed (.inl rfl) a, U.downed (.inr rfl) b⟩
  have P0 : Pulls c.p.ram d.p.ram := .of_same (ev _ (by decide)) (ev _ (by decide))
  refine Thru.drop ((pulls_foes T.here T.cells M (H.same fun a ha => hh a (headKept_all ha))).bind fun f x => ?_)
  have sv : ∀ i ∈ saved, f.p.ram i = c.p.ram i := fun i hi => (x.saved i hi).trans (T.saved i hi)
  rcases x.how with ⟨M', P⟩ | o
  · refine (half_wide hn hn x.here x.body x.herd M'.play.mode M'.play.size M'.play.freeze M'.armed).mono fun g R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sv i hi), fun e8 => ?_⟩
    rcases R.rel.2.2 with o | ⟨_, A, _⟩
    · exact absurd e8 o.ne
    · have k := after_rest A e8
      exact (P0.trans P).trans (.of_same (k _ (by decide)) (k _ (by decide)))
  · exact (later_else hn hn x.here x.body x.herd o).mono fun g R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sv i hi), fun e8 => absurd e8 R.rel.2⟩

/-- **A tick keeps `Jumped` and `Pulled`**, if he is still under control behind it; wherever he is, paused or not. -/
theorem pulled_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Pulls c.p.ram c'.p.ram := by
  have t := late_tick (R := fun r r' => r' 0x0E = 8 → Pulls r r') E fun d h' hf e => by
    have two := E.ram.two
    have m := E.ram.mem
    rw [← e] at two m S H
    exact pulls_body hn h' hf two m S H
  exact fun k c' y => (t.2 k c' y).2.ram.2

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_pull : ([(0x709, 0), (0x70A, 0x28)] : List (UInt16 × UInt8)).all (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

/-- **At the exit pipe.** -/
theorem _root_.Smb.Level.Room.Risen.fresh (h : Smb.Level.Room.Risen c) : Fresh c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x709, 0), (0x70A, 0x28)] : List (UInt16 × UInt8))) : c.p.ram a = v := h.fits.byte (List.all_eq_true.1 arrival_pull (a, v) m)
  exact ⟨w (by simp), .inl (w (by simp))⟩
theorem _root_.Smb.Level.Room.Risen.pulled (h : Smb.Level.Room.Risen c) : Pulled c.p.ram := .inr h.fresh

#print axioms pulled_tick
#print axioms Smb.Level.Room.Risen.pulled
end Smb.Level.Surface.Steer

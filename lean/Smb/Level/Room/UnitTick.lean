import Smb.Level.Play.EndingPhaseWalk
import Smb.Level.Play.EndingStep
import Smb.Level.Play.Ending
import Smb.Level.Play.ClockPhased

/-!
# A frame of play that does not move `$77F` leaves the game timer alone

`left` (24 for each unit of the game timer, and `$787`) goes down by at most 1 in a frame of play. Here: not at all in a frame that leaves `$77F` as it was
(`Area.still_left`), since such a frame is paused, and a paused frame keeps the cells `ruhe`. So with `n` the number of moves of `$77F`, `left + n` never goes down in
play. `Tied` carries that, and `Geared` carries `left + 24 * n`, which is what the two loads need: a load sets `$787` to 24 and takes one unit, so behind it
`left` is a multiple of 24, and a bound on `left + 24 * n` may be rounded up. That is the loss of up to 24 frames that a bound on `left + n` would take.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem left_same {r r' : Ram} (h : ∀ a ∈ ruhe, r' a = r a) : left r' = left r := by
  unfold left
  rw [count_eq ⟨h 0x7F8 (by decide), h 0x7F9 (by decide), h 0x7FA (by decide)⟩, h 0x787 (by decide)]

theorem phaseDown_ne {u : UInt8} (h : u ≤ 0x14) : phaseDown u ≠ u := by
  unfold phaseDown; split
  · rename_i e; rw [e]; decide
  · bv_decide

/-- Behind the timers' loop nothing changes `$77F` and `$09`. -/
theorem going_rest : ∀ e ∈ effsOf ((hitHere, hitWatch) :: hitRest), (∀ a b, e.1 a b → ∀ i ∈ [0x77F, 0x09], b i = a i) ∧ e.2.solo = false ∧ ∀ i ∈ [0x77F, 0x09], i ∈ e.2.held := by
  have same {a b : Ram} (h : b = a) : ∀ i ∈ [0x77F, 0x09], b i = a i := fun _ _ => h ▸ rfl
  have hit {a b : Ram} (h : Struck hits a b) : ∀ i ∈ [0x77F, 0x09], b i = a i := fun i hi =>
    h.2.2.2.2.1 i (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)
  intro e he
  simp only [effsOf, hitRest, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ e => hit e, rfl, by decide⟩
  · exact ⟨fun _ _ e => same e, rfl, by decide⟩
  · exact ⟨fun _ _ e => same e, rfl, by decide⟩
  · exact ⟨fun _ _ e => hit e, rfl, by decide⟩
  · refine ⟨fun a b e i hi => ?_, rfl, by decide⟩
    have e : TimeUp a b := e
    exact e.2 i (by revert i; decide) (by revert i; decide)
  · refine ⟨?_, rfl, by decide⟩
    rintro a b ⟨m, e, k⟩ i hi
    exact (k.same _ (by revert i; decide) (by revert i; decide)).trans (e.2.2 _ (by revert i; decide) (by revert i; decide))
  · exact ⟨fun _ _ e => same e, rfl, by decide⟩

/-- Up to the loop everything in `ruhe` stays; the loop moves `$77F`. -/
theorem rest_or_moved {r r' : Ram} (small : r 0x77F ≤ 0x14) (t : Trail resting (effsOf goingJoints) r r') :
    (∀ a ∈ ruhe, r' a = r a) ∨ r' 0x77F = phaseDown (r 0x77F) := by
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl t.1
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s', e, t⟩
  · exact .inl fun i hi => (t.1 i hi).trans (s.1 i hi)
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, ⟨z, e1, e2⟩, t⟩
  · exact .inl fun i hi => (t.1 i hi).trans ((s'.1 i hi).trans (s.1 i hi))
  have e1 : Phasing x z := e1
  have e2 : Counted z y := e2
  have k := Trail.keeps (I := [0x77F, 0x09]) (m := goWatch) _ rfl (by decide) going_rest t 0x77F (by decide)
  exact .inr (by rw [k, e2.2 _ (by decide), e1.phase, s2.1 _ (by decide), s'.1 _ (by decide), s.1 _ (by decide), phaseTick_eq small])

theorem hundred_mem {r : Ram} (d : Decimal r) (h : 100 ≤ count r) : (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem (r 0x7F8) = true := by
  obtain ⟨h1, h2⟩ := d.hundreds_pos h
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  revert h1 h2; generalize r 0x7F8 = u; intro h1 h2; bv_decide

/-- **A frame that leaves `$77F` as it was leaves the timer as it was**, in any area that fits `clock`, with `$747` at 0. -/
theorem Area.still_left {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (hb : ¬ Busy c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14) (h100 : 100 ≤ count c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) (still : c'.p.ram 0x77F = c.p.ram 0x77F) : left c'.p.ram = left c.p.ram := by
  have e := Area.ending_entry hA he t
  have x := run_frame_of (js := goingJoints) going_start going_frame e
    (.cons (walks_mem e.ram.mem hb) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, h7]) (.cons (hundred_mem t.digits h100) .nil))))
    (Needs.trivial (fun j hj r => by
      simp only [goingJoints, hitRest, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) _)
  obtain ⟨_, ⟨_, t⟩ | o⟩ := x.2 n c' tick
  · rcases rest_or_moved small t with p | m
    · exact left_same p
    · exact absurd (m.symm.trans still) (phaseDown_ne small)
  · exact (o.ram.task_ne play).elim

/-! ## The timer against the moves of `$77F` -/

/-- `Phased`, and `left + n` is at least `M` for the same `n`. -/
def Tied (N E M q : Nat) (r : Ram) : Prop := ∃ n, N ≤ n ∧ n + E ≤ q ∧ r 0x77F = phase n ∧ M ≤ left r + n

/-- `Phased`, and `left + 24 * n` is at least `V` for the same `n`. -/
def Geared (N E V q : Nat) (r : Ram) : Prop := ∃ n, N ≤ n ∧ n + E ≤ q ∧ r 0x77F = phase n ∧ V ≤ left r + 24 * n

variable {N E M V q : Nat} {r r' : Ram}

theorem Tied.phased (h : Tied N E M q r) : Phased N E q r := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
theorem Geared.phased (h : Geared N E V q r) : Phased N E q r := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
theorem Phased.tied (h : Phased N E q r) (l : M ≤ left r + N) : Tied N E M q r := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2, by have := h.1; omega⟩
theorem Tied.geared (h : Tied N E M q r) (l : V ≤ M + 23 * N) : Geared N E V q r := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, by have := h.1; have := h.2.2.2; omega⟩
theorem Tied.mono {N' E' q' : Nat} (h : Tied N E M q r) (n : N' ≤ N) (e : E' + q ≤ E + q') : Tied N' E' M q' r :=
  h.imp fun _ h => ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

/-- A run that moves `$77F` and takes at most 1 off the timer. -/
theorem Tied.moved (h : Tied N E M q r) (s : r' 0x77F = phaseDown (r 0x77F)) (l : left r ≤ left r' + 1) : Tied (N + 1) E M (q + 1) r' := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  exact ⟨n + 1, by omega, by omega, by rw [s, h3]; rfl, by omega⟩

/-- A run that leaves both. -/
theorem Tied.stayed (h : Tied N E M q r) (s : r' 0x77F = r 0x77F) (l : left r' = left r) : Tied N E M (q + 1) r' := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  exact ⟨n, h1, by omega, s.trans h3, by omega⟩

/-- **One run of play**, in any area that fits `clock`, with `$747` at 0: it moves `$77F` and takes at most 1 off the timer, or it is paused and takes nothing. -/
theorem Area.tied {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram) (hb : ¬ Busy c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0) (h100 : 100 ≤ count c.p.ram) (h : Tied N E M q c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) :
    Tied (N + 1) E M (q + 1) c'.p.ram ∨ c'.p.ram 0x09 = c.p.ram 0x09 ∧ Tied N E M (q + 1) c'.p.ram := by
  have h5 : c.p.ram 0x0E ≠ 5 := fun e => hb (.inl e)
  have small := h.phased.small
  rcases (Area.clock_phase hA he t.toTimed h0 h5 small (tick_of main_spec tick) play).2 with a | ⟨a, b⟩ | ⟨_, _, two⟩
  · exact .inl (h.moved a (Area.clock_runs hA he t h0 h5 (tick_of main_spec tick) play).2.2.2)
  · exact .inr ⟨b, h.stayed a (Area.still_left hA he t.toTimed hb h0 h7 small h100 tick play a)⟩
  · rw [h7] at two; exact absurd two (by decide)

/-- **The units**: what is left of the timer and the moves together, from the 8th move on. 38337 is `left` = 8889 at move 1227. -/
theorem units {n m : Nat} (g : 38337 ≤ left r + 24 * n) (l : left r + n ≤ left r' + m) (hm : n + 8 ≤ m) (k : r' 0x787 ≤ 0x18) :
    1235 + 370 ≤ m + count r' := by
  have := UInt8.le_iff_toNat_le.1 k
  simp only [show (0x18 : UInt8).toNat = 24 from rfl] at this
  rw [show left r' = 24 * count r' + (r' 0x787).toNat from rfl] at l
  omega

#print axioms Area.still_left
#print axioms Area.tied
#print axioms units
end Smb.Level.Play

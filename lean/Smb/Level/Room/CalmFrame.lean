import Smb.Level.Room.CalmDown
import Smb.Level.Room.CalmHead
import Smb.Level.Room.CalmTail
import Smb.Level.Room.CalmStep
import Smb.Level.Room.WalkMap
import Smb.Level.Play.Route

/-!
# A handler run in the bonus room, with his movement

`calm_frame`: from a state of `calm` in normal control, small and the first player's, with the room's block buffer and 100 or more on the
timer, one handler run is safe, `calm` holds again, and either the frame was a paused one and none of his cells changes (`Paused`), or he makes
the faithful step `tStepF` of the movement model from the state at the start of the frame (`Moved`).

What is asked of the model (`InPlace`) is asked for every byte the pad may give: the pad is read inside the frame.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Goal Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Model.Game Smb.Movement
open Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths
open Smb.Routine.BonusBG (collideF tStepF)
open Smb.Routine.BonusBufSub (preT)
open Smb.Routine.BonusMapKeep (CoinSub)
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr)
open Smb.Model.Game.BonusFrame (withA collideF_withA)
open Smb.Goal.BonusFaithDP (RoomBuf CoinMono CoinGone)

/-- His input in a frame that starts at `r`, when the pad gives `b`. -/
def padIn (r : Ram) (b : UInt8) : In := padInput b ((terrainTimers (tR r)).s.t783 != 0)

/-- What is asked of the state at the start of the frame, besides `calm`. -/
structure Ready (r : Ram) : Prop where
  state : ∀ d ∈ calmState, d.2.mem (r d.1) = true
  small : Small r
  room : RoomBuf (bufMapOf r)
  speed : r 0x9F + 0x40 < 0x80
  place : ∀ b, InPlace (bufMapOf r) (padIn r b) (tR r)

/-- A paused frame: his cells, the block buffer, the state of play and the game timer are left alone. -/
abbrev Paused (r r' : Ram) : Prop := followedHead.Still r r'

/-- The game timer over a frame: at most one unit of 1/24 goes. -/
structure Clocked (r r' : Ram) : Prop where
  left : left r ≤ left r' + 1
  count : count r ≤ count r' + 1
  small : r 0x787 ≤ 0x18 → r' 0x787 ≤ 0x18

/-- A frame in which he moves, with the byte `b` from the pad. -/
structure Moved (r : Ram) (b : UInt8) (r' : Ram) : Prop where
  pose : tR r' = tStepF (bufMapOf r) (padIn r b) (tR r)
  mono : CoinMono (bufMapOf r') (bufMapOf r)
  gone : CoinGone (bufMapOf r) (preT (padIn r b) (tR r)) (bufMapOf r')
  sub : CoinSub (bufMapOf r') (bufMapOf r)
  room : RoomBuf (bufMapOf r')
  small : Small r'
  high : r' 0xB5 = 1
  state : ∀ a ∈ stateCells, r' a = r a
  timer : Clocked r r'

/-! ## The cells -/

private theorem in_his {a : UInt16} (h : a ∈ hisCells) : a ∈ followed.held := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
private theorem in_buf {a : UInt16} (h : a ∈ bufferCells) : a ∈ followed.held := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
private theorem in_state {a : UInt16} (h : a ∈ stateCells) : a ∈ followed.held := List.mem_append_left _ (List.mem_append_right _ h)
private theorem in_clock {a : UInt16} (h : a ∈ clockCells) : a ∈ followed.held := List.mem_append_right _ h
private theorem in_head {a : UInt16} (h : a ∈ followed.held) : a ∈ followedHead.held := List.mem_append_left _ h

theorem tR_buffer {r r' : Ram} (h : ∀ a ∈ bufferCells, r' a = r a) : bufMapOf r' = bufMapOf r := by
  refine bufMapOf_congr fun i lo hi => h i ?_
  refine List.mem_map.2 ⟨i.toNat - 0x500, List.mem_range.2 ?_, ?_⟩
  · have := UInt16.le_iff_toNat_le.1 lo; have := UInt16.le_iff_toNat_le.1 hi
    simp at *; omega
  · have := UInt16.le_iff_toNat_le.1 lo
    rw [show 0x500 + (i.toNat - 0x500) = i.toNat by simp at this; omega]
    exact UInt16.ofNat_toNat

/-- The cells of `tR` but the two timers and the buttons held. -/
def poseCells : List UInt16 := [0x57, 0x705, 0x700, 0x33, 0x45, 0x1D, 0x703, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x708, 0x706, 0x6D, 0x86, 0x400, 0xB5, 0x490]

private theorem pose_his : ∀ a ∈ poseCells, a ∈ hisCells := by decide
private theorem pose_clock : ∀ a ∈ poseCells, a < 0x800 ∧ inRanges clockRanges a = false := by decide

theorem tR_down {r r' : Ram} (h : ∀ a ∈ poseCells, r' a = r a) (t1 : r' 0x783 = lower (r 0x783)) (t2 : r' 0x784 = lower (r 0x784))
    (b : r' 0x0D = r 0x0D) : tR r' = terrainTimers (tR r) := by
  simp only [poseCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  simp only [tR, terrainTimers, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, t1, t2, b, lower]
  rfl

theorem tR_held {r r' : Ram} (h : ∀ a ∈ poseCells, r' a = r a) (t1 : r' 0x783 = r 0x783) (t2 : r' 0x784 = r 0x784) :
    tR r' = withA (tR r) (r' 0x0D &&& 0x80) := by
  simp only [poseCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  simp only [tR, withA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, t1, t2]

private theorem withA_self {t : T} {a : UInt8} (h : t.s.prevA = a) : t = withA t a := by subst h; rfl
private theorem pre_prevA (x : In) (t : T) : (preT x t).s.prevA = heldA x := by unfold preT; rfl
private theorem pre_held (x : In) (t : T) : preT x t = withA (preT x t) (heldA x) := withA_self (pre_prevA x t)
private theorem withA_twice (t : T) (a b : UInt8) : withA (withA t a) b = withA t b := rfl

/-- The step ends with the A button of this frame as the one held. -/
theorem step_held (B : Map) (x : In) (t : T) : withA (tStepF B x t) (heldA x) = tStepF B x t := by
  show withA (collideF B x.down (preT x t)) (heldA x) = collideF B x.down (preT x t)
  rw [pre_held, collideF_withA, withA_twice]

theorem Paused.same {r r' : Ram} (p : Paused r r') : tR r' = tR r ∧ bufMapOf r' = bufMapOf r ∧ count r' = count r ∧ r' 0x787 = r 0x787 := by
  have k {a} (h : a ∈ hisCells) : r' a = r a := p.1 a (in_head (in_his h))
  have c {a} (h : a ∈ clockCells) : r' a = r a := p.1 a (in_head (in_clock h))
  refine ⟨?_, tR_buffer fun a h => p.1 a (in_head (in_buf h)), count_eq ⟨c (by decide), c (by decide), c (by decide)⟩, c (by decide)⟩
  rw [tR_held (fun a h => k (pose_his a h)) (k (by decide)) (k (by decide)), p.1 0x0D (List.mem_append_right _ (by decide))]
  rfl

theorem Paid.clocked {r r' : Ram} (h : Paid r r') : left r = left r' ∧ count r ≤ count r' + 1 ∧ (r 0x787 ≤ 0x18 → r' 0x787 ≤ 0x18) := by
  unfold Play.left
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩
  · rw [a, b]; exact ⟨rfl, by omega, id⟩
  · rw [a, b, c]; exact ⟨by simp; omega, by omega, fun _ => by decide⟩

/-! ## The frame -/
section
attribute [local irreducible] calm tidy tR bufMapOf tStepF preT

/-- The first half with what each cut does; `t` is his state at the start. -/
def headStations (t : T) : List (Station calm) :=
  [(.must, pauseJoint calm calm_limits, followedHead), (.gate, downJoint, followedHead), (.must, walkJoint t, followed)]

theorem head_cuts (t : T) : cuts2 (headStations t) = headCuts := rfl

theorem calm_kinds (t : T) :
    calm.Kinds followedHead.held calmState (0xAEF6, lastCalm) followedHead (headStations t) followed tailStations where
  start := calm_start
  gate := ⟨_, calm_gate⟩
  head := ⟨_, by rw [head_cuts]; exact calm_head⟩
  tail := ⟨_, calm_tail_ok⟩
  within := by native_decide
  ext := fun i hi => absurd hi (by rw [calm_ext]; omega)
  low := by native_decide

private theorem walk_state : ∀ a ∈ stateCells, a = 0x0E ∨ (a < 0x800 ∧ inRanges (moveRanges ++ hitRanges) a = false) := by decide
private theorem buffer_clock : ∀ a ∈ bufferCells, a < 0x800 ∧ inRanges clockRanges a = false := by
  have h : (bufferCells.all fun a => decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
  intro a ha
  simpa using List.all_eq_true.1 h a ha

/-- In front of his routine, behind the timers. -/
structure Timed1 (r a : Ram) : Prop where
  timed : tR a = terrainTimers (tR r)
  buffer : bufMapOf a = bufMapOf r
  state : ∀ i ∈ stateCells, a i = r i
  size : a 0x754 = r 0x754
  player : a 0x753 = r 0x753
  speed : a 0x9F = r 0x9F
  lowered : left r ≤ left a + 1
  count : count a = count r
  small : r 0x787 ≤ 0x18 → a 0x787 ≤ 0x18

theorem timed_of {r p d a : Ram} (s1 : followedHead.Still r p) (down : Down p d) (s2 : followedHead.Still d a) : Timed1 r a := by
  have o {i} (hi : i ∈ followedHead.held) (lt : i < 0x800) (no : inRanges clockRanges i = false) : a i = r i :=
    (s2.1 i hi).trans ((down.same i lt no).trans (s1.1 i hi))
  have h783 : (0x783 : UInt16) ∈ followedHead.held := in_head (in_his (by decide))
  have h784 : (0x784 : UInt16) ∈ followedHead.held := in_head (in_his (by decide))
  have h787 : (0x787 : UInt16) ∈ followedHead.held := in_head (in_clock (by decide))
  have c1 : Play.count p = Play.count r := count_eq ⟨s1.1 _ (in_head (in_clock (by decide))), s1.1 _ (in_head (in_clock (by decide))), s1.1 _ (in_head (in_clock (by decide)))⟩
  have c2 : Play.count a = Play.count d := count_eq ⟨s2.1 _ (in_head (in_clock (by decide))), s2.1 _ (in_head (in_clock (by decide))), s2.1 _ (in_head (in_clock (by decide)))⟩
  refine ⟨tR_down (fun i hi => o (in_head (in_his (pose_his i hi))) (pose_clock i hi).1 (pose_clock i hi).2) ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s2.1 _ h783, down.t783, s1.1 _ h783]
  · rw [s2.1 _ h784, down.t784, s1.1 _ h784]
  · exact o (List.mem_append_right _ (by decide)) (by decide) (by decide)
  · exact tR_buffer fun i hi => o (in_head (in_buf hi)) (buffer_clock i hi).1 (buffer_clock i hi).2
  · intro i hi
    have : ∀ a ∈ stateCells, a < 0x800 ∧ inRanges clockRanges a = false := by decide
    exact o (in_head (in_state hi)) (this i hi).1 (this i hi).2
  · exact o (in_head (in_his (by decide))) (by decide) (by decide)
  · exact o (in_head (in_his (by decide))) (by decide) (by decide)
  · exact o (in_head (in_his (by decide))) (by decide) (by decide)
  · have l := down.toLowered.left
    unfold Play.left at l ⊢
    rw [c2, s2.1 _ h787, ← c1, ← s1.1 _ h787]; exact l
  · rw [c2, down.toLowered.count, c1]
  · intro h
    rw [s2.1 _ h787]; exact down.toLowered.small (by rw [s1.1 _ h787]; exact h)

theorem Timed1.input {r a : Ram} (k : Timed1 r a) : input a = padIn r (a 0x6FC) := by
  have e : a 0x783 = (terrainTimers (tR r)).s.t783 := by
    rw [← k.timed]; unfold tR; rfl
  unfold Smb.Bound.RoomPaths.input padIn
  rw [e]

theorem Timed1.need {r a : Ram} (k : Timed1 r a) (h : Ready r) : WalkNeed (tR r) a := by
  refine ⟨⟨k.size.trans h.small.size, k.player.trans h.small.player⟩, (k.state _ (by decide)).trans ?_, by rw [k.speed]; exact h.speed,
    by rw [k.buffer]; exact h.room, k.timed, by rw [k.buffer, k.input]; exact h.place _⟩
  simpa [VS.mem] using h.state (0x70B, .set [0]) (by simp [calmState])

theorem head_needs {r : Ram} (h : Ready r) : Needs2 followedHead (headStations (tR r)) r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun q s'' => ⟨(timed_of (s.trans s') down s'').need h, fun _ _ => trivial⟩⟩

/-- What the two halves of a frame come to. -/
theorem frame_of {r r' : Ram} (ready : Ready r) (h : Halves lastCalm followedHead (effs2 (headStations (tR r))) followed (effs2 tailStations) r r') :
    Paused r r' ∨ ∃ b, Moved r b r' := by
  rcases h with t | ⟨s, kn, t, t'⟩
  · -- a frame that ends in the first half is paused
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    rcases t with t | t | ⟨p, d, s', down, t⟩
    · cases t.1
    · exact .inl (s.trans t.2.2)
    rcases t with t | t | ⟨x, y, s'', w, t⟩
    · cases t.1
    · cases t.1
    · cases t.1
  · right
    rcases t with t | t | ⟨a, b, s1, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    rcases t with t | t | ⟨p, d, s2, down, t⟩
    · cases t.1
    · cases t.2.1
    rcases t with t | t | ⟨x, y, s3, w, t⟩
    · cases t.1
    · cases t.1
    have w : Walk (tR r) x y := w
    have s4 : followed.Still y s := t.2
    have k := timed_of (s1.trans s2) down s3
    have q := behind_of t'
    have his {i} (hi : i ∈ hisCells) : r' i = y i := (q.same i (List.mem_append_left _ (List.mem_append_left _ hi))).trans (s4.1 i (in_his hi))
    have bufs : bufMapOf r' = bufMapOf y := tR_buffer fun i hi =>
      (q.same i (List.mem_append_left _ (List.mem_append_right _ hi))).trans (s4.1 i (in_buf hi))
    have stay {i} (hi : i ∈ stateCells) : r' i = y i := (q.same i (List.mem_append_right _ hi)).trans (s4.1 i (in_state hi))
    have still {i} (lt : i < 0x800) (no : inRanges (moveRanges ++ hitRanges) i = false) : y i = x i := w.same i lt no
    have wk := w.walked
    rw [k.input] at wk
    have held : r' 0x0D &&& 0x80 = heldA (padIn r (x 0x6FC)) := by
      rw [q.saved, s4.1 _ (in_his (by decide))]; exact wk.pad
    have sub : CoinSub (bufMapOf r') (bufMapOf r) := by rw [bufs, ← k.buffer]; exact wk.sub
    refine ⟨x 0x6FC, ?_, ?_, ?_, sub, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [tR_held (fun i hi => his (pose_his i hi)) (his (by decide)) (his (by decide)), wk.pose, k.buffer, held, withA_twice, step_held]
    · rw [bufs, ← k.buffer]; exact wk.mono
    · rw [bufs, ← k.buffer]; exact wk.gone
    · exact roomBuf_sub ready.room sub
    · exact (his (by decide)).trans wk.small.size
    · exact (his (by decide)).trans wk.small.player
    · exact (his (by decide)).trans wk.high
    · intro i hi
      rcases walk_state i hi with rfl | ⟨lt, no⟩
      · have e : r 0x0E = 8 := by simpa [VS.mem] using ready.state (0x0E, .set [8]) (by simp [calmState])
        rw [stay hi, wk.engine, e]
      · exact (stay hi).trans ((still lt no).trans (k.state i hi))
    · have c {i} (hi : i ∈ clockCells) : s i = x i := by
        have : ∀ i ∈ clockCells, i < 0x800 ∧ inRanges (moveRanges ++ hitRanges) i = false := by decide
        exact (s4.1 i (in_clock hi)).trans (still (this i hi).1 (this i hi).2)
      have cc : Play.count s = Play.count x := count_eq ⟨c (by decide), c (by decide), c (by decide)⟩
      have c7 : s 0x787 = x 0x787 := c (by decide)
      have ll : Play.left s = Play.left x := by unfold Play.left; rw [cc, c7]
      obtain ⟨p1, p2, p3⟩ := q.paid.clocked
      exact ⟨by rw [← p1, ll]; exact k.lowered, by rw [← k.count, ← cc]; exact p2, fun h => p3 (by rw [c7]; exact k.small h)⟩

/-- **One handler run in the bonus room.** -/
theorem calm_frame {c : Plan.Core} (e : Entry calm.Between c) (h : Ready c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ Entry calm.Between c' ∧ (Paused c.p.ram c'.p.ram ∨ ∃ b, Moved c.p.ram b c'.p.ram) := by
  have t := (calm_kinds (tR c.p.ram)).route e h.state (head_needs h) fun s _ _ _ => tail_needs s
  rw [calm_spec] at t
  refine ⟨t.1, fun n c' k => ?_⟩
  obtain ⟨n1, e'⟩ := t.2 n c' k
  exact ⟨n1, { e' with ram := e'.ram.1 }, frame_of h e'.ram.2⟩
end

#print axioms calm_frame
end Smb.Level.Room

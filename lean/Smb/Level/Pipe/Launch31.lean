import Smb.Level.Pipe.LaunchJoints
import Smb.Level.Pipe.LaunchGate
import Smb.Level.Pipe.Spec
import Smb.Bound.SweepPhysical
import Smb.Bound.SweepPlay

/-!
# The first 31 frames of play after the fastest start

`launch31`: from first control at charge 163, whatever is pressed, 31 runs of the handler are safe and he stays in normal
control; after them he is inside the envelope that `launch_way` starts, the level loader has not moved, and the state is one
of `blank`.

Each frame is one run of `Area.Kinds.route` in the area `launchA`, with `Sky` for his cells and the clock.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (readX)
open Smb.Bound.Sweep (Landing Layout Has Admitted areaTest whenControl exactly control)
open Smb.Bound.Sweep.Batches (at163)

/-! ## One frame -/

def launchJs1 : List (Station launchA) := [(.gate, flyJoint, launch1), (.opt, landJoint, launch2)]
def launchJs2 : List (Station launchA) := [(.must, timerJoint, launch3)]

theorem launch_kinds : launchA.Kinds (launch0.cells ++ normalStart.map (·.1)) normalStart launchLast launch0 launchJs1 launch3 launchJs2 where
  start := launch_start
  gate := ⟨_, launch_gate⟩
  head := ⟨_, launch_head⟩
  tail := ⟨_, launch_tail⟩
  within := launch_within
  ext i hi := by rw [launch_ext] at hi; exact absurd hi (Nat.not_lt_zero i)
  low := launch_low

/-- Up to the timer the clock's cells are left alone. -/
theorem clock_held {i : Nat} {r z : Ram} (c : Clock i r) (h : Trip false true launch0 launchEffs1 r z) : Clock i z := by
  refine c.congr fun a ha => ?_
  rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨x, b, h0, ⟨_, st⟩, h⟩
  · cases h
  · cases h
  have e : b a = r a := (st.same a (by revert a; decide) (by revert a; decide)).trans (h0.1 a (by revert a; decide))
  rcases h with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, p, h1, ⟨rfl, _⟩, _, h3⟩
  · exact (h.1 a (by clear e; revert a; decide)).trans e
  · cases h
  · exact (h3.1 a (by clear e; revert a; decide)).trans ((h1.1 a (by clear e; revert a; decide)).trans e)

theorem page_one {r : Ram} (m : launchA.Mem r) : r 0xB5 = 1 := by
  have : (gAt launchA.G 0xB5).sub (.set [1]) = true := by native_decide
  simpa [VS.mem] using VS.sub_sound this (m.glob 0xB5)

/-- **A frame of the launch**: it is safe, and it ends in the next frame's state. -/
theorem launch_run {i a : Nat} {c : Plan.Core} (e : Entry launchA.Between c) (s : Sky i a c.p.ram) (hi : i < Smb.Exec.Launch.frames) :
    Safe launchA.spec c ∧ ∀ n c', Tick launchA.spec c n c' → n = 1 ∧ Entry launchA.Between c' ∧ ∃ a', Sky (i + 1) a' c'.p.ram := by
  have run := launch_kinds.route e (fun d hd => ?_) ?_ ?_
  · refine ⟨run.1, fun n c' t => ?_⟩
    obtain ⟨h1, h2⟩ := run.2 n c' t
    exact ⟨h1, { h2 with ram := h2.ram.1 }, s.frame hi h2.ram.2⟩
  · simp only [normalStart, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, s.engine]
    · simp [VS.mem, s.steer.size]
  · refine ⟨fun h => (by cases h), fun x h0 => ⟨fun b o st => ?_, fun b _ => Needs2.trivial (fun j hj _ => ?_) b⟩⟩
    · obtain ⟨a', m⟩ := (s.keep h0).move hi o st; exact ⟨i, a', m⟩
    · rw [List.mem_singleton.1 hj]; exact True.intro
  · intro z m _ t
    refine ⟨fun h => (by cases h), fun x h => ⟨?_, fun b _ => True.intro⟩⟩
    have k := (clock_held s.clock t).congr (r' := x) fun a ha => h.1 a (by revert a; decide)
    have hi : i < 31 := hi
    refine ⟨k.idle, k.high (by omega), ?_⟩
    rw [h.1 0xB5 (by decide), page_one m]; decide

/-! ## The start -/

def launchClock : Layout := [(0x137, 0), (0x138, 0), (0x7F8, 4), (0x7F9, 0), (0x7FA, 0)]

theorem launch_fits : at163.ready.all (whenControl (areaTest Play.launch31Text)) = true := by native_decide
theorem launch_clock : at163.ready.all (whenControl fun s => exactly s launchClock) = true := by native_decide

/-- First control at charge 163: `Landing`, in one of the states of the checked start. -/
def Fast (q : Nat) (c : Plan.Core) : Prop := q = 163 ∧ Landing c ∧ Admitted at163.ready c

/-- Whoever has control by charge 163 is there. -/
theorem fast_start {c d : Plan.Core} {k : Nat} {E : Cls} (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d) (early : k ≤ 163)
    (hit : control d.p.ram) : Fast k d :=
  ⟨(Smb.Bound.Sweep.Batches.fast_landing boot path early hit).1, (Smb.Bound.Sweep.Batches.fast_landing boot path early hit).2.1,
    (Smb.Bound.Sweep.Batches.exact_control boot path early hit).2⟩

theorem Fast.entry {q : Nat} {c : Plan.Core} (h : Fast q c) : Entry launchA.Between c := by
  obtain ⟨s, fit, t⟩ := h.2.2.on_control h.2.1.controls launch_fits
  exact fit.entry_of_text h.2.1.code h.2.1.aligned t

theorem Fast.sky {q : Nat} {c : Plan.Core} (h : Fast q c) : Sky 0 0 c.p.ram := by
  have o := h.2.1.opening
  have b := o.begins
  obtain ⟨s, fit, t⟩ := h.2.2.on_control h.2.1.controls launch_clock
  have k := fit.exactly t
  have p := h.2.1.position
  have x : ofX (readX c.p.ram) = Smb.Exec.Launch.start.x := by
    simp only [ofX, readX, b.still.1, b.still.2.1, b.still.2.2, o.launch_state.1.1, o.launch_state.1.2.1, o.launch_state.1.2.2]
    rfl
  have ps : posn c.p.ram = 10240 := by unfold posn; rw [p.2.1, p.2.2.1]; rfl
  refine ⟨b.engine, b.steer, .start x (by omega), .start x (by omega), ⟨page_one h.entry.ram.mem, .inl ⟨rfl, o.launch_state.2, o.place_ground.2.1,
    o.layout.atByte _ _ (by decide), o.layout.atByte _ _ (by decide)⟩⟩, ?_⟩
  · have d1 := k.atByte 0x7F8 4 (by decide)
    have d2 := k.atByte 0x7F9 0 (by decide)
    have d3 := k.atByte 0x7FA 0 (by decide)
    refine ⟨⟨k.atByte _ _ (by decide), k.atByte _ _ (by decide)⟩, ?_, ?_, ?_⟩
    · rw [d1, d2, d3]; decide
    · unfold time; rw [d1, d2, d3]; decide
    · unfold time; rw [d1, d2, d3]; decide

/-! ## The end -/

/-- After 31 frames. -/
structure Out31 (c : Plan.Core) : Prop where
  entry : Entry blank.Between c
  engine : c.p.ram 0x0E = 8
  time : c.p.ram 0x747 = 0
  cloud : c.p.ram 0x756 = 0
  steer : Steer c.p.ram
  way : Way (40 * 256) 417 28 12 c.p.ram
  load : Behind blank.listEnd (384 + 3 * 31) c.p.ram
  lead : Lead 384 c.p.ram
  short : ahead c.p.ram ≤ 812
  /-- The screen has not moved. -/
  screen : Scroll.screen c.p.ram = 0

theorem launch_end : blank.listEnd = 0x62 := by native_decide

theorem launch_out {a : Nat} {c : Plan.Core} (e : Entry launchA.Between c) (s : Sky 31 a c.p.ram) : Out31 c := by
  have m := e.ram.mem
  have ah : ahead c.p.ram = 384 := by
    unfold ahead rest Sum.column
    rw [open_one m 0x725 1, open_one m 0x726 8, open_one m 0x71F 0, open_one m 0x73D 0]
    decide
  have pc : pace c.p.ram = posn c.p.ram := pace_posn (open_of m).flat s.left.room
  have w : Launch (40 * 256) Smb.Exec.Launch.frames (pace c.p.ram) (readX c.p.ram) (airLeft c.p.ram) := by
    rw [pc]
    exact ⟨s.run.1, .inr (by have := Launch.done s.run; omega)⟩
  refine ⟨e.widen launch_blank, s.engine, open_one m 0x747 0, open_one m 0x756 0, s.steer, launch_way s.steer w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [launch_end, open_one m 0x72C 10]; decide
  · omega
  · unfold Lead; omega
  · omega
  · unfold Scroll.screen; rw [open_one m 0x71A 0, open_one m 0x71C 0]; decide

/-! ## The leg -/

/-- `spec_pipe` of `Smb.Level.Pipe.Through`, which this file does not need otherwise. -/
private theorem spec_of {A : Area} (hw : A.world = 0) (hl : A.level = 0) (he : A.ev = [3]) : A.spec = pipeSpec := by
  cases A
  simp only at hw hl he
  subst hw hl he
  unfold Area.spec pipeSpec
  congr 1
  funext r
  have e : ([3] : List UInt8).contains (r 0x0E) = (r 0x0E == 3) := by simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  simp only [Area.evOut, leftRam, pipeRam, e]

theorem launchA_spec : launchA.spec = pipeSpec := spec_of (by native_decide) (by native_decide) (by native_decide)

/-- **The launch.** From first control at charge 163, whatever is pressed, 31 handler runs are safe, he is never interrupted,
and then he is at most where `launch_way` says. No deadline matters: the end is always met at charge 194. -/
theorem launch31 (T : Nat) : Leg pipeSpec T Fast fun q c => q = 163 + 31 ∧ Out31 c := by
  refine Leg.of_inv (fun q c => ∃ i a, i < 31 ∧ q = 163 + i ∧ Entry launchA.Between c ∧ Sky i a c.p.ram)
    (fun q c h => ⟨0, 0, by decide, h.1, h.entry, h.sky⟩) ?_ ?_
  · rintro q c _ ⟨i, a, hi, _, e, s⟩
    rw [← launchA_spec]; exact (launch_run e s hi).1
  · rintro q c n c' _ ⟨i, a, hi, hq, e, s⟩ t _
    rw [← launchA_spec] at t
    obtain ⟨rfl, e', a', s'⟩ := (launch_run e s hi).2 n c' t
    by_cases h : i + 1 < 31
    · exact .inl ⟨i + 1, a', h, by omega, e', s'⟩
    · obtain rfl : i = 30 := by omega
      exact .inr ⟨by omega, launch_out e' s'⟩

#print axioms fast_start
#print axioms launch31
end Smb.Level.Pipe

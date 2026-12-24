import Smb.Bound.SweepFirstLeg
import Smb.Level.Pipe.WideJoints
import Smb.Level.Pipe.WideGate
import Smb.Level.Pipe.Launch31
import Smb.Level.Play.CountedFrame

/-!
# The first 31 frames of play from any first control, a paused run not counted

`launch_run`: a run of the handler in state `Sky i` either is paused, `$09` stays and it is `Sky i` again, or `$09` goes up and it is `Sky (i + 1)`.
`launch_out`: after 31 runs that count he is where `Pipe.launch31` has him.
-/
namespace Smb.Level.Pipe.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Sim.Reader (upd upd_same upd_other)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (readX)
open Smb.Bound.Sweep (Landing Has FreshStart freshLayout)

open Ins Scroll in
/-- `incJoint` for an area in which `$747` is 0: only `$09` has to be free. -/
def tallyJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts [(0x09, .top)] = true) : Joint A where
  cut := incCut A.G
  eff := Counted
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [incCut, Bool.and_eq_true] at hpre
    have B {a v} (h : stageCode.contains (a, v) = true) := stage_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre.1 hh.p)
    have is0 := is_at f hpc
    simp only [incCut] at is0
    refine one (inc_zp (b := 9) (n := 0x811B) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0x8119) rfl) ?_ c is0
    rw [show (9 : UInt8).toUInt16 = 9 by decide]
    have f3 := (nz_3C c.p.regs.p (c.p.ram 9 + 1)).trans fl
    have m2 : A.Mem (upd c.p.ram 9 (c.p.ram 9 + 1)) := f.mem.put1 hl hf (v := .top) (by simp) rfl
    intro c' J
    have e9 : c'.p.ram 9 = c.p.ram 9 + 1 := by rw [J.ram, upd_same]
    have eo {i : UInt16} (h' : i ≠ 9) : c'.p.ram i = c.p.ram i := by rw [J.ram, upd_other _ _ _ _ h']
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨e9, fun a h' => eo h'⟩, fun a ha => eo (by revert a; decide)⟩
    exact ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact flags_mem _ f3, by rw [J.regs]; exact irq f3, J.bad,
      put_cells (fun d hd _ => hh.cells d hd) (fun i _ hn => eo hn) (by rw [e9]; exact mapVS_mem (f := (· + 1)) (known_mem hh 9)),
      m'.glob, fun _ _ => rfl⟩

def launchJs1 : List (Station launchA) := [(.must, pauseJoint launchA launch_limits, counting launch0),
  (.gate, tallyJoint launchA launch_limits launch_tally, counting launch0), (.must, flyJoint, counting launch1), (.opt, landJoint, counting launch2)]
def launchJs2 : List (Station launchA) := [(.must, timerJoint, counting launch3)]

theorem launch_kinds : launchA.Kinds ((counting launch0).cells ++ normalStart.map (·.1)) normalStart launchLast (counting launch0) launchJs1 (counting launch3) launchJs2 where
  start := launch_start
  gate := ⟨_, launch_gate⟩
  head := ⟨_, launch_head⟩
  tail := ⟨_, launch_tail⟩
  within := launch_within
  ext i hi := by rw [launch_ext] at hi; exact absurd hi (Nat.not_lt_zero i)
  low := launch_low

section
variable {r r' z : Ram} {i a : Nat}

theorem plainly {m : Follow} (h : (counting m).Still r r') : m.Still r r' ∧ r' 0x09 = r 0x09 :=
  ⟨⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), h.2⟩, h.1 _ List.mem_cons_self⟩

/-- `$09` is none of the cells of `launch0`. -/
theorem counted_still (h : Counted r r') : launch0.Still r r' := .of_same fun a ha => h.2 a (by revert a; decide)

/-- The first half of a run that counts, as `Sky.frame` wants it. -/
theorem head_counts (t : Trip false true (counting launch0) (effs2 launchJs1) r z) :
    ∃ y, launch0.Still r y ∧ Trip false true launch0 launchEffs1 y z ∧ z 0x09 = r 0x09 + 1 := by
  obtain ⟨x0, x, h1, h2, t⟩ := Trip.must t
  have h2 : x = x0 := h2
  subst h2
  obtain ⟨u, y, h3, h4, t⟩ := t.goes
  have h4 : Counted u y := h4
  obtain ⟨p, q, h5, ⟨o, st⟩, t⟩ := t.must
  have h1 := plainly h1
  have h3 := plainly h3
  have h5 := plainly h5
  have c : q 0x09 = r 0x09 + 1 := by rw [st.same _ (by decide) (by decide), h5.2, h4.1, h3.2, h1.2]
  refine ⟨y, (h1.1.trans h3.1).trans (counted_still h4), ?_⟩
  rcases t.opt with t | ⟨u, v, h6, ⟨h7, h8⟩, t⟩
  · have h6 := plainly t.2
    exact ⟨.inr (.inr ⟨p, q, h5.1, ⟨o, st⟩, .inl ⟨rfl, rfl, h6.1⟩⟩), h6.2.trans c⟩
  · subst h7
    have h6 := plainly h6
    have h9 := plainly t.2
    exact ⟨.inr (.inr ⟨p, q, h5.1, ⟨o, st⟩, .inr (.inr ⟨_, _, h6.1, ⟨rfl, h8⟩, rfl, h9.1⟩)⟩), h9.2.trans (h6.2.trans c)⟩

theorem page_one (m : launchA.Mem r) : r 0xB5 = 1 := by
  have : (gAt launchA.G 0xB5).sub (.set [1]) = true := by native_decide
  simpa [VS.mem] using VS.sub_sound this (m.glob 0xB5)

/-- **A run in the launch.** -/
theorem launch_run {c : Plan.Core} (e : Entry launchA.Between c) (s : Sky i a c.p.ram) (hi : i < Smb.Exec.Launch.frames) :
    Safe launchA.spec c ∧ ∀ n c', Tick launchA.spec c n c' → n = 1 ∧ Entry launchA.Between c' ∧
      (c'.p.ram 0x09 = c.p.ram 0x09 ∧ Sky i a c'.p.ram ∨ c'.p.ram 0x09 = c.p.ram 0x09 + 1 ∧ ∃ a', Sky (i + 1) a' c'.p.ram) := by
  have run := launch_kinds.route e (fun d hd => ?_) ?_ ?_
  · refine ⟨run.1, fun n c' t => ?_⟩
    obtain ⟨h1, h2⟩ := run.2 n c' t
    refine ⟨h1, { h2 with ram := h2.ram.1 }, ?_⟩
    rcases h2.ram.2 with h | ⟨z, kn, h, t⟩
    · have h := plainly (gate_end h (by simp))
      exact .inl ⟨h.2, s.keep h.1⟩
    · obtain ⟨y, h1, h2, h3⟩ := head_counts h
      obtain ⟨p, q, h4, h5, t⟩ := t.must
      have h4 := plainly h4
      have h6 := plainly t.2
      have h5 : Ticks p q := h5
      refine .inr ⟨?_, (s.keep h1).frame hi (.inr ⟨z, kn, h2, .inr (.inr ⟨p, q, h4.1, h5, rfl, h6.1⟩)⟩)⟩
      rw [h6.2, h5.same _ (by decide) (by decide), h4.2, h3]
  · simp only [normalStart, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, s.engine]
    · simp [VS.mem, s.steer.size]
  · refine ⟨fun h => (by cases h), fun x h0 => ⟨trivial, fun x' e => ?_⟩⟩
    have e : x' = x := e
    subst e
    refine ⟨fun h => (by cases h), fun y h1 => ⟨trivial, fun y' e1 => ?_⟩⟩
    have s1 := ((s.keep (plainly h0).1).keep (plainly h1).1).keep (counted_still e1)
    refine ⟨fun h => (by cases h), fun x h0 => ⟨fun b o st => ?_, fun b _ => Needs2.trivial (fun j hj _ => ?_) b⟩⟩
    · obtain ⟨a', m⟩ := (s1.keep (plainly h0).1).move hi o st; exact ⟨i, a', m⟩
    · rw [List.mem_singleton.1 hj]; exact True.intro
  · intro z m _ t
    refine ⟨fun h => (by cases h), fun x h => ⟨?_, fun b _ => True.intro⟩⟩
    obtain ⟨y, h1, h2, _⟩ := head_counts t
    have h := (plainly h).1
    have k := (clock_held (s.keep h1).clock h2).congr (r' := x) fun a ha => h.1 a (by revert a; decide)
    have hi : i < 31 := hi
    refine ⟨k.idle, k.high (by omega), ?_⟩
    rw [h.1 0xB5 (by decide), page_one m]; decide

/-! ## The start and the end -/

/-- A first control of a new game is a start of the launch. -/
theorem _root_.Smb.Bound.Sweep.FreshStart.sky {c : Plan.Core} (h : FreshStart c) (e : Entry launchA.Between c) : Sky 0 0 c.p.ram := by
  have o := Smb.Bound.Sweep.Landing.opening h.landing
  have b := o.begins
  have k : Has c.p.ram freshLayout := h.fresh
  have p := h.landing.position
  have x : ofX (readX c.p.ram) = Smb.Exec.Launch.start.x := by
    simp only [ofX, readX, b.still.1, b.still.2.1, b.still.2.2, o.launch_state.1.1, o.launch_state.1.2.1, o.launch_state.1.2.2]
    rfl
  have ps : posn c.p.ram = 10240 := by unfold posn; rw [p.2.1, p.2.2.1]; rfl
  refine ⟨b.engine, b.steer, .start x (by omega), .start x (by omega), ⟨page_one e.ram.mem, .inl ⟨rfl, o.launch_state.2, o.place_ground.2.1,
    o.layout.atByte _ _ (by decide), o.layout.atByte _ _ (by decide)⟩⟩, ?_⟩
  · have d1 := k.atByte 0x7F8 4 (by decide)
    have d2 := k.atByte 0x7F9 0 (by decide)
    have d3 := k.atByte 0x7FA 0 (by decide)
    refine ⟨⟨k.atByte _ _ (by decide), k.atByte _ _ (by decide)⟩, ?_, ?_, ?_⟩
    · rw [d1, d2, d3]; decide
    · unfold time; rw [d1, d2, d3]; decide
    · unfold time; rw [d1, d2, d3]; decide

theorem launch_out {c : Plan.Core} (e : Entry launchA.Between c) (s : Sky 31 a c.p.ram) : Out31 c := by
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
  · rw [Pipe.launch_end, open_one m 0x72C 10]; decide
  · omega
  · unfold Lead; omega
  · omega
  · unfold Scroll.screen; rw [open_one m 0x71A 0, open_one m 0x71C 0]; decide
end

#print axioms launch_run
#print axioms launch_out
end Smb.Level.Pipe.Wide

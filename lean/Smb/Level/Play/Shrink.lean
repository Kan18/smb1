import Smb.Level.Play.ShrinkEnds
import Smb.Level.Play.ShrinkHit
import Smb.Level.Play.Sized
import Smb.Level.Play.EndingStep

/-!
# A hurt Mario while the picture shrinks: one frame

`$0E` = `$A` (hurt), `$70B` = 1 (his size changes), `$747` at `$CA` to `$F0`, in any area that fits `clock`. `Area.shrinks` says what one frame does (`Shrunk`). A paused frame changes nothing. In any other,
with `p` the state behind the count and `s` the state behind his routine:

* `Routine p s`: the routine is `sizeRam`: no movement, but a jump may start, and the screen scrolls by the old `$6FF`. At the screen's edges the scroll may set his place and stop him.
* `After s r'`: the collision and the rest. Either he took the pole (`$0E` = 4, or already 5, or 6), or (`Body`) his place is the same or one pixel away with speed 0 (`Shift`); his height, `$9F`, `$433`, `$1D`
  are the same but for a hit with his head or a landing (`Air`); `$0E` is `$A`, or 3 (into a pipe, only as he lands), or 6 (only below the screen).
* `Pic`: `$70B`/`$70D` go on in every fourth frame, and `$70B` gets 0 when `$70D` was 9.

`Shrunk.left`: the screen moves only if `$755` was `$50` or more.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.SpeedPlay (scC)
open Smb.Model.Play
namespace Shrink
open Smb.Level.Play.Idle

/-- **From the body of a frame to the tick**, in `passing`. -/
theorem passing_tick {R : Ram → Ram → Prop} {c : Plan.Core} (he : Entry passing.Between c)
    (body : ∀ d : Plan.Core, At 0x808F 0xFC d → d.p.regs.p &&& 0x3C = 0x24 → d.p.ram = c.p.ram → Thru passing.spec [] d (passing.Ran R d.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => passing.Between r ∧ R c.p.ram r) c' := by
  rw [← passing_oneOne]
  have quiet : passing.spec.out c.p.ram = false := he.ram.mem.quiet passing_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := body (Mach.run 5 t).core head.here q5 ram5
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have low : (gAt passing.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
      have := VS.sub_sound low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨n, hn, e⟩ := this
      rw [← e]; exact (by native_decide : ∀ n ∈ List.range 0x80, n.toUInt8 < 0x80) n (List.mem_range.2 hn)

/-! ## His routine -/

structure Routine (p s : Ram) : Prop where
  dry : Dry p
  agree : ∀ i ∈ still, Mcell i = true → s i = sizeRam p i
  other : ∀ i ∈ still, inRanges moveRanges i = false → s i = p i

theorem Front.of {r p q : Ram} (h : Front r p) (e : ∀ i ∈ still, q i = p i) : Front r q :=
  ⟨fun i hi a b => (e i hi).trans (h.same i hi a b), h.two, (e _ (by decide)).trans h.count, (e _ (by decide)).trans h.turn⟩

theorem size_piece {c : Plan.Core} (h : Mid 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) c) (one : c.p.ram 0x70B = 1) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) :
    Thru passing.spec [] c fun c' => Mid 0xB15A 0xF7 (hurtC [1] ++ homeC) c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ ∃ p, (∀ i ∈ still, p i = c.p.ram i) ∧ Routine p c'.p.ram := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have h' : Mid 0xB0E9 0xF7 (hurtC [1] ++ groundC ++ homeC) c := h.with fun d hd => by
    simp only [hurtC, groundC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact k _ (by simp [hurtC])
    · exact k _ (by simp [hurtC])
    · simp [VS.mem, one]
    · simpa [VS.mem] using st
    · exact k _ (by simp [homeC])
    · exact k _ (by simp [homeC])
  refine (leg (m := stillM) (js := [(.must, sizeJ, stillM)]) move_ok (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
  obtain ⟨p, s, k1, z, t⟩ := Trip.must t
  have z : Sizing p s := z
  have pe : ∀ i ∈ still, p i = c.p.ram i := k1.1
  have lt : ∀ i ∈ still, i < 0x800 := by decide
  exact ⟨p, pe, z.dry, fun i hi m => (t.2.1 i hi).trans (z.agree (by rw [pe 0x1D (by decide)]; exact st) i m), fun i hi m => (t.2.1 i hi).trans (z.same i (lt i hi) m)⟩

/-- Behind the routine `$1D` is 0, 1 or 2 again. -/
theorem size_state {p : Ram} (d : Dry p) (st : p 0x1D = 0 ∨ p 0x1D = 1 ∨ p 0x1D = 2) : sizeRam p 0x1D = 0 ∨ sizeRam p 0x1D = 1 ∨ sizeRam p 0x1D = 2 := by
  rw [size_keep p _ (by decide), phys_frame _ _ (by decide)]
  have sw : crouchApply (ctrlInApply p) 0x704 = 0 := by simpa (config := { decide := true }) [crouchApply, ctrlInApply] using d.swim
  have e : crouchApply (ctrlInApply p) 0x1D = p 0x1D := by simp (config := { decide := true }) [crouchApply, ctrlInApply]
  show jumpApply (crouchApply (ctrlInApply p)) 0x1D = 0 ∨ jumpApply (crouchApply (ctrlInApply p)) 0x1D = 1 ∨ jumpApply (crouchApply (ctrlInApply p)) 0x1D = 2
  generalize crouchApply (ctrlInApply p) = q at *
  unfold jumpApply
  split
  · exact .inr (.inl rfl)
  · rw [e]; exact st

/-! ## Behind his routine -/

/-- What a hurt frame leaves as it was behind his routine, even on the pole: among it the screen's edges, `$B5`, `$45`, `$700`, `$703`, `$747`, `$754` and the frame counter. -/
def keptC : List UInt16 := fixG.filter fun a => ![0x70B, 0x70D, 0x755, 0x7F8].contains a

structure Body (s r' : Ram) : Prop where
  own : ∀ i ∈ ([0x33, 0x400, 0x705, 0x70F, 0x713] : List UInt16), r' i = s i
  lock : r' 0x723 = s 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ s 0xB5
  air : Air s r'
  shift : Shift s r'
  task : r' 0x0E = 0xA ∨ r' 0x0E = 3 ∧ r' 0x1D = 0 ∨ r' 0x0E = 6 ∧ r' 0x723 = 1

structure After (s r' : Ram) : Prop where
  kept : ∀ i ∈ keptC, r' i = s i
  pic : Pic s r'
  sees : r' 0x755 = r' 0x86 - r' 0x71C ∨ s 0x09 &&& 1 = 1 ∧ r' 0x755 = s 0x755
  goes : Body s r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5 ∨ r' 0x0E = 6

theorem after_of {s x y r' : Ram} (h : Hit s x) (l : Low x y) (e : Ends y r') : After s r' := by
  have g : ∀ i ∈ fixG, x i = s i := fun i hi => h.elim (fun q => q.fix i ((by decide : ∀ i ∈ fixG, i ∈ fixP) i hi)) fun q => q.fix i hi
  have yg : ∀ i ∈ fixG, y i = s i := fun i hi => (l.same i ((by decide : ∀ i ∈ fixG, i ∈ lowC) i hi)).trans (g i hi)
  have ry : ∀ i ∈ endL, r' i = y i := e.same
  refine ⟨fun i hi => (ry i ((by decide : ∀ i ∈ keptC, i ∈ endL) i hi)).trans (yg i ((by decide : ∀ i ∈ keptC, i ∈ fixG) i hi)), ?_, ?_, ?_⟩
  · have p := e.pic
    unfold Pic at p ⊢
    rw [yg 0x70B (by decide), yg 0x70D (by decide), yg 0x09 (by decide)] at p
    exact p
  · have p := e.sees
    unfold Sees at p
    rw [← ry 0x86 (by decide), ← ry 0x71C (by decide), yg 0x09 (by decide), yg 0x755 (by decide)] at p
    exact p
  rcases h with h | h
  · left
    have xs : ∀ i ∈ fixP, x i = s i := h.fix
    have xr : ∀ i ∈ lowC, i ∈ endL → r' i = x i := fun i a b => (ry i b).trans (l.same i a)
    refine ⟨fun i hi => (xr i (by revert i; decide) (by revert i; decide)).trans (xs i (by revert i; decide)), ?_, ?_, ?_, ?_⟩
    · rw [ry 0x723 (by decide)]
      have k := l.lock
      rw [xs 0x723 (by decide), xs 0xB5 (by decide)] at k
      exact k
    · exact h.air.of (xr _ (by decide) (by decide)) (xr _ (by decide) (by decide)) (xr _ (by decide) (by decide)) (xr _ (by decide) (by decide))
    · exact h.shift.of (xr _ (by decide) (by decide)) (xr _ (by decide) (by decide)) (xr _ (by decide) (by decide))
    · rw [xr 0x1D (by decide) (by decide), ry 0x723 (by decide)]
      rcases e.task with t | ⟨t, _⟩
      · rw [t]
        rcases l.task with u | u
        · rw [u]
          exact h.goes.elim .inl fun k => .inr (.inl k)
        · exact .inr (.inr u)
      · rcases l.task with u | ⟨u, _⟩
        · rw [u] at t; rcases h.goes with k | ⟨k, _⟩ <;> (rw [k] at t; exact absurd t (by decide))
        · rw [u] at t; exact absurd t (by decide)
  · right
    rcases e.task with t | ⟨_, t⟩
    · rw [t]
      rcases l.task with u | ⟨u, _⟩
      · rw [u, h.goes]; exact .inl rfl
      · rw [u]; exact .inr (.inr rfl)
    · exact .inr (.inl t)

/-- **From the collision to the end**, whether his size still changes or not. -/
theorem behind {u : List UInt8} (hu : ∀ v ∈ u, v ∈ ([0, 1] : List UInt8)) {c : Plan.Core} (h : Mid 0xB15A 0xF7 (hurtC u ++ homeC) c)
    (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru passing.spec [] c (passing.Ran After c.p.ram) := by
  have k : ∀ d ∈ hurtC u ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  have eB : c.p.ram 0x70B ∈ ([0, 1] : List UInt8) := hu _ (by simpa [VS.mem] using k (0x70B, .set u) (by simp [hurtC]))
  have h' : Mid 0xB15A 0xF7 (hurtC [0, 1] ++ groundC ++ homeC) c := h.with fun d hd => by
    simp only [hurtC, groundC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact k _ (by simp [hurtC])
    · exact k _ (by simp [hurtC])
    · simpa [VS.mem] using eB
    · simpa [VS.mem] using st
    · exact k _ (by simp [homeC])
    · exact k _ (by simp [homeC])
  refine (legH (m := flyM) (js := hitJs) hit_ok (by decide) (by decide) (fun j hj r => by
    simp only [hitJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨trivial, fun r' _ _ => ?_⟩
      have three : r' 0x9F = 0 ∨ 1 ≤ r' 0x9F ∧ r' 0x9F < 0x80 ∨ 0x80 ≤ r' 0x9F := by generalize r' 0x9F = v; bv_decide
      rcases three with e | e | e
      · exact ⟨zeroC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]⟩
      · exact ⟨downC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
      · exact ⟨upC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simp [e])⟩
    · trivial
    · trivial
    · trivial
    · exact coin_need r
    all_goals trivial) h').bind fun c1 ⟨m1, s1, t1⟩ => ?_
  have hit := hit_read eA t1
  refine (leg (m := feetM) (js := deepJs) deep_ok (by decide) (by decide) (fun j hj r => by
    simp only [deepJs, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) m1).bind fun c2 ⟨m2, s2, t2⟩ => ?_
  have low := low_read t2
  have g : ∀ i ∈ fixG, c2.p.ram i = c.p.ram i := fun i hi => (low.same i ((by decide : ∀ i ∈ fixG, i ∈ lowC) i hi)).trans
    (hit.elim (fun q => q.fix i ((by decide : ∀ i ∈ fixG, i ∈ fixP) i hi)) fun q => q.fix i hi)
  have rng := within_iff.1 (mem_bytes.1 (k (0x747, bytes (within 0xC9 0xEF)) (by simp [hurtC])))
  have sl : Sleeps c2.p.ram := by
    refine ⟨?_, ?_, ?_, ?_, by rw [g 0x746 (by decide)]; exact h0, by rw [g 0x7F8 (by decide)]; exact h1⟩
    · have x : c1.p.ram 0x0E ∈ ([3, 4, 0xA] : List UInt8) := by
        rcases hit with q | q
        · rcases q.goes with e | ⟨e, _⟩ <;> simp [e]
        · simp [q.goes]
      rcases low.task with e | ⟨e, _⟩
      · rw [e]; exact (by decide : ∀ v ∈ ([3, 4, 0xA] : List UInt8), v ∈ ([3, 4, 6, 9, 0xA, 0xC] : List UInt8)) _ x
      · rw [e]; decide
    · rw [g 0x70B (by decide)]; simpa using eB
    · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans (by decide) rng.1)
    · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans rng.2 (by decide))
  exact (ends m2 sl).mono fun c3 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), after_of hit low R.rel⟩

/-! ## The frame -/

/-- **What a frame does while he is hurt and his size changes.** -/
inductive Shrunk (r r' : Ram) : Prop
  | paused (same : Paused r r')
  | runs (p s : Ram) (count : Front r p) (move : Routine p s) (after : After s r')

/-- He is hurt and his size changes. -/
structure Shrinks (r : Ram) : Prop where
  task : r 0x0E = 0xA
  size : r 0x70B = 1
  low : 0xCA ≤ r 0x747
  high : r 0x747 ≤ 0xF0
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2

theorem shrink_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (z : Shrinks c.p.ram) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru passing.spec [] c (passing.Ran Shrunk c.p.ram) := by
  refine (front front_ok (by decide) (by decide) h hf h2 mem (fun d hd => by
    simp only [shrinkC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, z.task]
    · exact mem_bytes.2 (by simp [within, z.low, z.high])
    · simp [VS.mem, z.size])).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, p, f, k⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .paused R.rel⟩
  have f := f.of (q := c1.p.ram) k.1
  have e (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) := f.same i hi a b
  refine (size_piece m1 ((e _ (by decide) (by decide) (by decide)).trans z.size) (by rw [e 0x1D (by decide) (by decide) (by decide)]; exact z.state)).bind fun c2 ⟨m2, s2, q, hq, mv⟩ => ?_
  have f := f.of hq
  have st2 : c2.p.ram 0x1D = 0 ∨ c2.p.ram 0x1D = 1 ∨ c2.p.ram 0x1D = 2 := by
    rw [mv.agree 0x1D (by decide) (by decide)]
    exact size_state mv.dry (by rw [f.same 0x1D (by decide) (by decide) (by decide)]; exact z.state)
  refine (behind (by decide) m2 st2 ?_ ?_).mono fun c3 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), .runs q _ f mv R.rel⟩
  · rw [mv.other 0x746 (by decide) (by decide), f.same 0x746 (by decide) (by decide) (by decide)]; exact h0
  · rw [mv.other 0x7F8 (by decide) (by decide), f.same 0x7F8 (by decide) (by decide) (by decide)]; exact h1

/-! ## What follows for single cells -/

theorem Routine.edges {p s : Ram} (h : Routine p s) : ∃ lock lr, hc s = scC (hc p) lock lr := by
  obtain ⟨lock, lr, e⟩ := hc_size p
  refine ⟨lock, lr, Eq.trans ?_ e⟩
  have g (i : UInt16) (hi : i ∈ still) (m : Mcell i = true) := h.agree i hi m
  simp only [Smb.Bound.SpeedLink.hc, g 0x6D (by decide) (by decide), g 0x86 (by decide) (by decide), g 0x400 (by decide) (by decide), g 0x71A (by decide) (by decide), g 0x71C (by decide) (by decide),
    g 0x71B (by decide) (by decide), g 0x71D (by decide) (by decide), g 0x3A1 (by decide) (by decide), g 0x57 (by decide) (by decide), g 0x6FF (by decide) (by decide),
    g 0x755 (by decide) (by decide), g 0x785 (by decide) (by decide), g 0x09 (by decide) (by decide)]

/-- His routine leaves these alone: `$B5`, facing, the speeds' tables and fractions. -/
theorem Routine.same {p s : Ram} (h : Routine p s) : ∀ i ∈ ([0xB5, 0x33, 0x700, 0x703, 0x705, 0x400, 0x70B, 0x70D, 0x754, 0x747, 0x09, 0x755, 0x723] : List UInt16), s i = p i := by
  intro i hi
  by_cases m : inRanges moveRanges i = false
  · exact h.other i ((by decide : ∀ i ∈ ([0xB5, 0x33, 0x700, 0x703, 0x705, 0x400, 0x70B, 0x70D, 0x754, 0x747, 0x09, 0x755, 0x723] : List UInt16), i ∈ still) i hi) m
  rw [h.agree i ((by decide : ∀ i ∈ ([0xB5, 0x33, 0x700, 0x703, 0x705, 0x400, 0x70B, 0x70D, 0x754, 0x747, 0x09, 0x755, 0x723] : List UInt16), i ∈ still) i hi)
    ((by decide : ∀ i ∈ ([0xB5, 0x33, 0x700, 0x703, 0x705, 0x400, 0x70B, 0x70D, 0x754, 0x747, 0x09, 0x755, 0x723] : List UInt16), Mcell i = true) i hi), sizeRam_eq]
  have s1 : relApply (scrollApply (ctrl2Apply (xPhysApply (Smb.Bound.Opening33.source p)))) i = xPhysApply (Smb.Bound.Opening33.source p) i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold scrollApply
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
        rfl
  rw [s1]
  clear s1 m
  rw [phys_frame _ i (by revert i; decide)]
  show jumpApply (crouchApply (ctrlInApply p)) i = p i
  rw [jump_frame _ i (by revert i; decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply]

theorem left_c (a : HC) (lock lr : UInt8) (h : a.p755 < 0x50) : (scC a lock lr).lp = a.lp ∧ (scC a lock lr).lx = a.lx ∧ (scC a lock lr).rp = a.rp ∧ (scC a lock lr).rx = a.rx := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [scC, HC.L, HC.R, HC.P, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

/-- **The screen moves only if he was at pixel 80 or more of it** when `$755` was last set. -/
theorem Shrunk.left {r r' : Ram} (h : Shrunk r r') (near : r 0x755 < 0x50) : r' 0x71A = r 0x71A ∧ r' 0x71C = r 0x71C := by
  cases h with
  | paused same => exact ⟨same _ (by decide), same _ (by decide)⟩
  | runs p s f m a =>
    obtain ⟨lock, lr, e⟩ := m.edges
    have k := left_c (hc p) lock lr (show p 0x755 < 0x50 by rw [f.same 0x755 (by decide) (by decide) (by decide)]; exact near)
    rw [← e] at k
    exact ⟨((a.kept _ (by decide)).trans k.1).trans (f.same _ (by decide) (by decide) (by decide)), ((a.kept _ (by decide)).trans k.2.1).trans (f.same _ (by decide) (by decide) (by decide))⟩

theorem speed_c (a : HC) (lock lr : UInt8) : (scC a lock lr).spd = a.spd ∨ (scC a lock lr).spd = 0 := by
  have h : ∀ (c : Prop) [Decidable c], (if c then (0 : UInt8) else a.spd) = a.spd ∨ (if c then (0 : UInt8) else a.spd) = 0 := fun c _ => by split <;> simp
  exact h _

/-- His speed stays, or it is 0: at the screen's edge, or at a wall. -/
theorem Shrunk.speed {r r' : Ram} (h : Shrunk r r') (n : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5 ∧ r' 0x0E ≠ 6) : r' 0x57 = r 0x57 ∨ r' 0x57 = 0 := by
  cases h with
  | paused same => exact .inl (same _ (by decide))
  | runs p s f m a =>
    obtain ⟨lock, lr, e⟩ := m.edges
    have k := speed_c (hc p) lock lr
    rw [← e] at k
    have k : s 0x57 = r 0x57 ∨ s 0x57 = 0 := by rw [← f.same 0x57 (by decide) (by decide) (by decide)]; exact k
    rcases a.goes with g | g | g | g
    · rcases g.shift with ⟨w, _⟩ | ⟨w, _⟩
      · rw [w]; exact k
      · exact .inr w
    · exact absurd g n.1
    · exact absurd g n.2.1
    · exact absurd g n.2.2

end Shrink
open Shrink

/-- **One frame while he is hurt and his size changes**, in any area that fits `clock`: the frame is safe, and it is as `Shrunk` says. -/
theorem Area.shrinks {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Shrinks c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ Shrunk c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  passing_tick e fun _ h hf er => shrink_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ z) (er ▸ h0) (er ▸ hundred t.digits h100)

#print axioms Area.shrinks
#print axioms Shrink.Shrunk.left
end Smb.Level.Play

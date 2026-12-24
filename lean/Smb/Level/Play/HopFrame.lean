import Smb.Level.Play.BackAlive
import Smb.Level.Play.FromHop

/-!
# One frame of normal control with `$1D` at his routine in sight

`Paced` does not say whether his routine ran with `$1D` = 0. `Went r c d y z r'` is a frame from `r` to `r'` with the states inside it: `c` where his routine begins, `d`
behind his movement, `y` and `z` before and behind a push out of a wall. What `X_Physics` sees in `$1D` is `source c 0x1D`: 0 only if he was on the ground and did not jump.

* `Went.hopped`: such a frame is `Hopped`, for every counter that goes as `HopRun` says.
* `HopStep air off link r c r'`: what a counter kept by `link : Nat → Ram → Prop` has to meet in such a frame; `HopStep.hopped` gives the next counter.
* `Aloft high`: the counter read off `$1D`, with `high a` for "he cannot land in the next `a - 1` runs"; `Aloft.step` says what is left to show of `high`.
* `Area.Checks.went`: one tick from normal control into normal control, at any size, is a paused frame or a `Went`; `Area.Checks.hops` with a counter.

Nothing here is about one level. What lets him land or step off the ground is a premise everywhere.

Not used so far, and not finished: no `high` is given, so nobody has shown `Aloft.step`'s premises for a place of a level. `Area.Checks.hops` asks for `step` for every
way to cut the tick into a `Went`, and these cuts say nothing of `$CE`; whoever needs the height shows `HopStep` in the run that follows it (`Surface.HopCross`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX raw source stopped)
open Smb.Exec.Launch (airAfter allowL)
open Smb.Model.Play

variable {air n n' : Nat} {off : Prop} {r c d y z r' : Ram}

/-! ## The routine and the push -/

/-- What `X_Physics` leaves and only the push out of a wall changes before the enemies. -/
def strides : List UInt16 := 0x57 :: mine

/-- `pace` reads only his place and the screen's. -/
theorem mine_pace {r r' : Ram} (e : ∀ i ∈ mine, r' i = r i) : pace r' = pace r := by
  have l : (hc r').L = (hc r).L := by simp only [hc, HC.L, e 0x71A (by decide), e 0x71C (by decide)]
  have d : (hc r').D = (hc r).D := by simp only [hc, HC.D, HC.L, HC.P, e 0x6D (by decide), e 0x86 (by decide), e 0x71A (by decide), e 0x71C (by decide)]
  have u : (hc r').sub = (hc r).sub := e 0x400 (by decide)
  unfold pace q32
  rw [l, d, u]

private theorem stride_push {b c d : Ram} (e : ∀ i ∈ strides, c i = b i) (p : Push.Pushed c d) :
    ∃ x, Push.Pushed b x ∧ ∀ i ∈ strides, x i = d i := by
  refine ⟨fun i => if i ∈ Push.pushed then d i else b i, ⟨fun i hi => ite_eq_right hi, ?_⟩, fun i hi => ?_⟩
  · have q := p.2
    have k {i : UInt16} (hi : i ∈ Push.pushed) : (if i ∈ Push.pushed then d i else b i) = d i := ite_eq_left hi
    simp only [Push.px, k (i := 0x57) (by decide), k (i := 0x6D) (by decide), k (i := 0x86) (by decide), e 0x57 (by decide), e 0x6D (by decide), e 0x86 (by decide)] at q ⊢
    exact q
  · show (if i ∈ Push.pushed then d i else b i) = d i
    split
    · rfl
    · rename_i k; rw [p.1 i k, e i hi]

/-- `body_moved`, as far as his place and his speed cells go: of the collision it needs only that it leaves those alone. -/
theorem stride_moved {a b c d : Ram} (n : a 0x0E ≠ 0x0B) (s : Steer a) (world : (hc a).L < 0xFF00) (st : Stepped a b) (bc : ∀ i ∈ strides, c i = b i)
    (cd : d = c ∨ Push.Pushed c d) :
    pace d ≤ pace a + allowL (speed a) ∧ readX d = stopped (readX (raw (source a))) (d 0x57) ∧ (d 0x57 = speed a ∨ d 0x57 = 0) := by
  have go {x : Ram} (p : x = b ∨ Push.Pushed b x) (e : ∀ i ∈ strides, x i = d i) :
      pace d ≤ pace a + allowL (speed a) ∧ readX d = stopped (readX (raw (source a))) (d 0x57) ∧ (d 0x57 = speed a ∨ d 0x57 = 0) := by
    have h := (body_moved n s world st (.refl _ _) rfl p).2
    have e1 : pace x = pace d := mine_pace fun i hi => e i (List.mem_cons_of_mem _ hi)
    have e2 : readX x = readX d := by
      simp only [readX, e 0x57 (by decide), e 0x705 (by decide), e 0x33 (by decide), e 0x45 (by decide), e 0x700 (by decide), e 0x703 (by decide)]
    rw [e1, e2, e 0x57 (by decide)] at h
    exact h
  rcases cd with rfl | p
  · exact go (.inl rfl) fun i hi => (bc i hi).symm
  · obtain ⟨x, k, e⟩ := stride_push bc p
    exact go (.inr k) e

/-- `paced_moved` with the counter: `n'` behind the run as `$1D` at `X_Physics` has it. -/
theorem hopped_moved {a b c d : Ram} (e8 : a 0x0E = 8) (dry : a 0x74E ≠ 0) (s : Steer a) (world : (hc a).L < 0xFF00)
    (st : Stepped a b) (bc : ∀ i ∈ strides, c i = b i) (cd : d = c ∨ Push.Pushed c d) {v : UInt8}
    (hv : v = d 0x57 ∨ v = 0) (cnt : HopRun air off n (source a 0x1D) n') : Hopped air off (readX a) n (pace a) { readX d with v } n' (pace d) := by
  obtain ⟨g2, g3, g4⟩ := stride_moved (by rw [e8]; decide) s world st bc cd
  obtain ⟨_, c74E, c0E, _, c0A, c0C, cg, _⟩ := source_cells a e8
  have step := Smb.Bound.Opening33.read_raw (source a)
  rw [Stride.source_x, c0E, e8] at step
  have ok : speedOk (readX (raw (source a))).v = true := speed_ok s.speed
  refine .inr ⟨_, _, _, _, _, _, _, _, cnt, by rw [c74E]; exact dry, fun h0 => ⟨(cg h0).2, c0A⟩, fun _ => c0C, step, ok, ?_, ?_, g2⟩
  · rcases hv with rfl | rfl
    · exact g4
    · exact .inr rfl
  · rw [g3]; rfl

/-! ## A frame with the states inside it -/

/-- What his routine reads that is kept from the start of a frame up to it. -/
def enters : List UInt16 := mine ++ [0x57, 0x9F, 0x433, 0x1D, 0x0E, 0x70B, 0x74E]

/-- Behind the push nothing moves him, but for a full stop. -/
structure Kept (r r' : Ram) : Prop where
  own : ∀ i ∈ mine, r' i = r i
  speed : r' 0x57 = r 0x57 ∨ r' 0x57 = 0

theorem Kept.of_drift {r r' : Ram} (h : Drift r r') : Kept r r' := ⟨h.own, h.speed⟩
theorem Kept.trans {a b c : Ram} (h : Kept a b) (k : Kept b c) : Kept a c :=
  ⟨fun i hi => (k.own i hi).trans (h.own i hi), k.speed.elim (fun e => e ▸ h.speed) .inr⟩
theorem Kept.pace {r r' : Ram} (h : Kept r r') : Stride.pace r' = Stride.pace r  := mine_pace h.own
theorem Kept.speeds {r r' : Ram} (h : Kept r r') : readX r' = { readX r with v := r' 0x57 } := by
  simp only [readX, h.own 0x705 (by decide), h.own 0x33 (by decide), h.own 0x45 (by decide), h.own 0x700 (by decide), h.own 0x703 (by decide)]

/-- A frame from `r` to `r'` in which his routine runs. -/
structure Went (r c d y z r' : Ram) : Prop where
  /-- Up to his routine nothing is done to him. -/
  ready : ∀ i ∈ enters, c i = r i
  move : Stepped c d
  /-- The collision, up to the push, leaves his place and his speed cells alone. -/
  hit : ∀ i ∈ strides, y i = d i
  push : z = y ∨ Push.Pushed y z
  rest : Kept z r'

theorem Went.on {w : Ram} (h : Went r c d y z w) (k : Kept w r') : Went r c d y z r' := { h with rest := h.rest.trans k }

theorem Went.drift (h : Went r c d y z r') : Drift r c := .of_same fun a ha => h.ready a (by revert a; decide)

/-- **Such a frame is `Hopped`.** -/
theorem Went.hopped (h : Went r c d y z r') (g : Hale r) (e8 : r 0x0E = 8) (z0 : r 0x70B = 0) (dk : r 0x74E ≠ 0) (world : (hc r).L < 0xFF00)
    (cnt : HopRun air off n (source c 0x1D) n') : Hopped air off (readX r) n (pace r) (readX r') n' (pace r') := by
  have e {i : UInt16} (hi : i ∈ enters) : c i = r i := h.ready i hi
  have gc := h.drift.hale g
  have S : Steer c := ⟨(e (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have wc : (hc c).L < 0xFF00 := by
    have : (hc c).L = (hc r).L := by simp only [hc, HC.L, e (i := 0x71A) (by decide), e (i := 0x71C) (by decide)]
    rw [this]; exact world
  have P := hopped_moved ((e (by decide)).trans e8) (by rw [e (by decide)]; exact dk) S wc h.move h.hit h.push (v := r' 0x57) h.rest.speed cnt
  have ex : readX c = { readX r with v := r 0x57 } := by rw [h.drift.speeds, e (by decide)]
  rw [ex, h.drift.pace] at P
  rw [h.rest.speeds, h.rest.pace]; exact P

/-! ## The counter -/

/-- **What the counter needs of a run**, `link a` saying of a state that `a` frames of air are certain; `c` is the state where his routine begins. -/
structure HopStep (air : Nat) (off : Prop) (link : Nat → Ram → Prop) (r c r' : Ram) : Prop where
  /-- A counter that is not 0 is one of a state in the air. -/
  up : ∀ {a}, a ≠ 0 → link a r → r 0x1D ≠ 0
  /-- From the ground without a jump: he is there again, … -/
  stay : link 0 r → source c 0x1D = 0 → r' 0x1D = 0 → link 0 r'
  /-- … or he has stepped off it, which he may only where `off` holds. -/
  leave : link 0 r → source c 0x1D = 0 → r' 0x1D ≠ 0 → off ∧ link 1 r'
  /-- He jumps. -/
  jump : link 0 r → source c 0x1D ≠ 0 → link air r'
  /-- In the air one frame is used up; from 1 he may land or not. -/
  fly : ∀ {a}, a ≠ 0 → link a r → ∃ a' ∈ airAfter a, link a' r'

/-- In the air his routine sees that he is. -/
theorem Went.up (h : Went r c d y z r') (e8 : r 0x0E = 8) (u : r 0x1D ≠ 0) : source c 0x1D ≠ 0 :=
  (source_cells c ((h.ready _ (by decide)).trans e8)).2.2.2.2.2.2.2 (by rw [h.ready _ (by decide)]; exact u)

/-- Where his routine sees him on the ground, he was there. -/
theorem Went.ground (h : Went r c d y z r') (e8 : r 0x0E = 8) (u : source c 0x1D = 0) : r 0x1D = 0 :=
  Decidable.byContradiction fun k => h.up e8 k u

theorem HopStep.run {link : Nat → Ram → Prop} (s : HopStep air off link r c r') (h : Went r c d y z r') (e8 : r 0x0E = 8) (l : link n r) :
    ∃ n', link n' r' ∧ HopRun air off n (source c 0x1D) n' := by
  by_cases a0 : n = 0
  · subst a0
    by_cases s0 : source c 0x1D = 0
    · by_cases g : r' 0x1D = 0
      · exact ⟨0, s.stay l s0 g, fun _ _ => .inl rfl, fun _ k => absurd s0 k, fun k => absurd rfl k⟩
      · obtain ⟨o, l'⟩ := s.leave l s0 g
        exact ⟨1, l', fun _ _ => .inr ⟨rfl, o⟩, fun _ k => absurd s0 k, fun k => absurd rfl k⟩
    · exact ⟨air, s.jump l s0, fun _ k => absurd k s0, fun _ _ => rfl, fun k => absurd rfl k⟩
  · obtain ⟨n', m, l'⟩ := s.fly a0 l
    exact ⟨n', l', fun k => absurd k a0, fun k => absurd k a0, fun _ => ⟨h.up e8 (s.up a0 l), m⟩⟩

/-- **One run, with the counter.** -/
theorem HopStep.hopped {link : Nat → Ram → Prop} (s : HopStep air off link r c r') (h : Went r c d y z r') (g : Hale r) (e8 : r 0x0E = 8) (z0 : r 0x70B = 0)
    (dk : r 0x74E ≠ 0) (world : (hc r).L < 0xFF00) (l : link n r) :
    ∃ n', link n' r' ∧ Hopped air off (readX r) n (pace r) (readX r') n' (pace r') :=
  let ⟨n', l', k⟩ := s.run h e8 l
  ⟨n', l', h.hopped g e8 z0 dk world k⟩

/-- The counter is 0 on the ground, and in the air a number `a` with `high a`: he cannot land in the next `a - 1` runs. Of `a` = 1 nothing is asked. -/
def Aloft (high : Nat → Ram → Prop) (a : Nat) (r : Ram) : Prop := a = 0 ∧ r 0x1D = 0 ∨ a ≠ 0 ∧ r 0x1D ≠ 0 ∧ (2 ≤ a → high a r)

/-- **What is left to show of `high` in a run**: where he may step off the ground, that a jump takes him high enough, and that he does not land before the counter is 1. -/
theorem Aloft.step {high : Nat → Ram → Prop} (h : Went r c d y z r') (e8 : r 0x0E = 8) (some : air ≠ 0)
    (leave : r 0x1D = 0 → source c 0x1D = 0 → r' 0x1D ≠ 0 → off)
    (jump : r 0x1D = 0 → source c 0x1D ≠ 0 → r' 0x1D ≠ 0 ∧ (2 ≤ air → high air r'))
    (fly : ∀ a, 2 ≤ a → r 0x1D ≠ 0 → high a r → r' 0x1D ≠ 0 ∧ (3 ≤ a → high (a - 1) r')) : HopStep air off (Aloft high) r c r' where
  up a0 l := (l.resolve_left fun k => a0 k.1).2.1
  stay _ _ g := .inl ⟨rfl, g⟩
  leave _ s0 g := ⟨leave (h.ground e8 s0) s0 g, .inr ⟨by decide, g, fun k => absurd k (by decide)⟩⟩
  jump l s0 := by
    have r0 : r 0x1D = 0 := (l.resolve_right fun k => k.1 rfl).2
    exact .inr ⟨some, jump r0 s0⟩
  fly {a} a0 l := by
    obtain ⟨_, u, hi⟩ := l.resolve_left fun k => a0 k.1
    by_cases a1 : a = 1
    · subst a1
      by_cases g : r' 0x1D = 0
      · exact ⟨0, by decide, .inl ⟨rfl, g⟩⟩
      · exact ⟨1, by decide, .inr ⟨by decide, g, fun k => absurd k (by decide)⟩⟩
    · obtain ⟨g, k⟩ := fly a (by omega) u (hi (by omega))
      refine ⟨a - 1, by unfold airAfter; rw [ite_eq_right a1]; exact List.mem_singleton.2 rfl, .inr ⟨by omega, g, fun _ => k (by omega)⟩⟩

/-! ## One tick -/

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N b s l : Nat}

/-- **A frame from normal control into normal control**: paused, or his routine runs. -/
def Goes (r r' : Ram) : Prop := (∀ i ∈ allCells, r' i = r i) ∨ r' 9 = r 9 + 1 ∧ ∃ c d y z, Went r c d y z r'

/-- The head of a frame, in one piece. -/
theorem Kit.went_head (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) r r') : r' 9 = r 9 + 1 ∧ ∃ c d y z, Went r c d y z r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  have h2 : Counted a b' := h2
  obtain ⟨dr, _, es, _⟩ := runs_end (by simp) h5 h6 h7
  have e9 : c 9 = r 9 + 1 := by rw [h3.1 9 (by decide), h2.1, h1.1 9 (by decide)]
  refine ⟨?_, c, d, y, z, fun i hi => ?_, h4, fun i hi => ?_, h6, .of_drift dr⟩
  · rw [es _ (by decide), h4.same 9 (by decide) (by decide), e9]
  · have k : i ∈ allCells ∧ i ≠ 9 := by revert i; decide
    rw [h3.1 i k.1, h2.2 i k.2, h1.1 i k.1]
  · simp only [strides, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact h5.col.1 _ (by decide)
    · have k : i = 0x6FF ∨ i ∈ colliding.held := by revert i; decide
      rcases k with rfl | k
      · exact h5.same _ (by simp)
      · exact h5.col.1 i k

/-- **One tick from normal control**, at any size: if it ends in normal control, it is paused or a `Went`. The premises are those of `Area.Checks.loose`. -/
theorem Area.Checks.went (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    ∀ m c', Tick A.spec c m c' → c'.p.ram 0x0E = 8 → Goes c.p.ram c'.p.ram := by
  have room := k.room
  have sk : Sinks c.p.ram := fun e => by rw [h.engine] at e; cases e
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have dk := k.dry _ he.ram.mem
  refine fun m c' t => ((K.step K.h8 K.tBack (by decide) he ?_ (Kit.loose_needs R hn T hl h dk) (fun r' t _ => .inl (waiting_same (gate_end t (by simp))))
    (P := fun r' => r' 0x0E = 8 → Goes c.p.ram r') (Q := fun s => s 9 = c.p.ram 9 + 1 ∧ ∃ a d y z, Went c.p.ram a d y z s)
    (fun s kn t => ⟨(Kit.loose_head R hn t T hl h dk).1, Kit.went_head t⟩) (fun s T => Kit.need_back hb T)
    (fun s r' kn t T q e8 => ?_) (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_back sk).2 m c' t).2.ram.2.1
  · simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  · obtain ⟨d, e9⟩ := Kit.back_alive t T hb3 e8
    obtain ⟨n9, a, u, y, z, w⟩ := q
    exact .inr ⟨e9.trans n9, a, u, y, z, w.on (.of_drift d)⟩

/-- **One tick with a counter.** `link` is any relation that a paused frame keeps (`rest`) and that meets `HopStep` in the others (`step`). The tick is paused, and the
counter is kept, or `$09` goes on by one and the frame is `Hopped`. -/
theorem Area.Checks.hops {link : Nat → Ram → Prop} (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') (e8 : c'.p.ram 0x0E = 8) {a : Nat} (i : link a c.p.ram)
    (rest : (∀ i ∈ allCells, c'.p.ram i = c.p.ram i) → link a c'.p.ram)
    (step : c'.p.ram 9 = c.p.ram 9 + 1 → ∀ u d y z, Went c.p.ram u d y z c'.p.ram → HopStep air off link c.p.ram u c'.p.ram) :
    (c'.p.ram 9 = c.p.ram 9 ∧ readX c'.p.ram = readX c.p.ram ∧ pace c'.p.ram = pace c.p.ram ∧ link a c'.p.ram) ∨
      c'.p.ram 9 = c.p.ram 9 + 1 ∧ ∃ a', link a' c'.p.ram ∧ Hopped air off (readX c.p.ram) a (pace c.p.ram) (readX c'.p.ram) a' (pace c'.p.ram) := by
  rcases K.went R hn he h T hb hl m c' t e8 with same | ⟨n9, u, d, y, z, w⟩
  · have dr : Drift c.p.ram c'.p.ram := .of_same fun i hi => same i (by revert i; decide)
    refine .inl ⟨same _ (by decide), ?_, dr.pace, rest same⟩
    rw [dr.speeds, same 0x57 (by decide)]; rfl
  · exact .inr ⟨n9, (step n9 u d y z w).hopped w h.hale h.engine h.size (k.dry _ he.ram.mem) (T.world (by omega)) i⟩
end

#print axioms Went.hopped
#print axioms HopStep.hopped
#print axioms Aloft.step
#print axioms Area.Checks.went
#print axioms Area.Checks.hops
end Smb.Level.Play

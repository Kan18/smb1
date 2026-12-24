import Smb.Level.Surface.BriskSet

/-!
# How he comes down beside the pole's base block: a closed set

`Comes c` is a set of heights and speeds of a Mario of any size, from pixel 3009.5 on:

* he stands (`stands`), or his height and speed are `Strong` (`strong`: every jump, and every slip off a ledge of row `$90` or higher);
* `slips`: `k` movements ago he slipped off the block's own top (row `$A0`). That fall alone takes 4 frames in the block's row, and then `$57` is at most twice `k`;
* `waited`: a jump off the floor whose first movement came late, with A let go by then (a frame in which he grows or shrinks can do that);
* `soon`: whatever else he brings along from further left, as a stomp there: he is on the floor within `n` movements and at 2.5 pixels each is not at pixel 3153.5 by then.

`Comes.next`: a frame of `Round.Walks` keeps it. `Comes.brisk`: from pixel 3153.5 on it gives `Brisk`.

Not proved here are three things about the frame (`Smooth`): he goes 2.5 pixels to the right at most; he bumps his head only at `$97` or higher up; and he slips off the block's top to the left. That
there is no enemy is in `Falls`, which has no stomp.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

theorem u16_b1 {p : UInt16} (h : p < 0xB000) : p < 0xB100 := by bv_decide
theorem u16_a0 {p : UInt16} (h : 0xA500 ≤ p) : 0xA000 ≤ p := by bv_decide

theorem few_brisk {c : Foot} (h : few c.air = true) : Brisk c := by
  unfold few at h
  constructor
  · intro _ _ _ p q
    rw [ite_eq_left p] at h
    rcases Bool.or_eq_true_iff.1 h with k | k
    · exact (u16_absurd (of_decide_eq_true k) q).elim
    · exact ⟨2, quickB_ok k, .inl (Nat.le_refl _)⟩
  · intro _ _ _ p q
    rw [ite_eq_right (u16_not_lt p)] at h
    rcases Bool.or_eq_true_iff.1 h with k | k
    · exact (u16_absurd q (of_decide_eq_true k)).elim
    · exact ⟨2, quickB_ok k, .inl (Nat.le_refl _)⟩

/-! ## Slipping off the block's top -/

/-- `k` movements behind the ledge; `f` is `$416`. -/
def slid (f : UInt16) (d : UInt8) : Nat → AirS
  | 0 => ⟨0xA000 + f, 0, d, d⟩
  | k + 1 => airMove (slid f d k) true

def slidOk (k : Nat) (a : AirS) : Bool := 0xB000 ≤ a.p || (k ≤ 10 && a.w < 0x8000 &&
  (if a.p < 0xA500 then (airMove a true).p < 0xA500 || quickB 3 a || (quickB 4 a && k ≤ 5) else quickB 2 a || (quickB 3 a && k ≤ 6)))
theorem slid_table : ∀ d ∈ ([0x70, 0x60, 0x90] : List UInt8), ∀ f : Nat, f < 256 → ∀ k : Nat, k < 12 → slidOk k (slid f.toUInt16 d k) = true := by native_decide

structure Slips (k : Nat) (c : Foot) : Prop where
  few : k ≤ 10
  path : ∃ f : Nat, f < 256 ∧ plain c.air = slid f.toUInt16 c.air.d k
  speed : sv c.x.v ≤ 2 * k

/-! ## A jump off the floor that began late -/

def airOn (a : AirS) : List AirS := (airWays a).filter (·.p < 0xB000)
def growAir : Nat → List AirS → Std.HashSet AirS → Std.HashSet AirS
  | 0, _, h => h
  | n + 1, l, h =>
    if l.isEmpty then h else
    let (next, h) := l.foldl (init := ([], h)) fun a s => (airOn s).foldl (init := a) fun (l, h) t => if h.contains t then (l, h) else (t :: l, h.insert t)
    growAir n next h
def lateJumps : Std.HashSet AirS := growAir 200 airFirst (Std.HashSet.ofList airFirst)
def lateOk : Bool := airFirst.all lateJumps.contains && lateJumps.toList.all fun a => pulls.contains (a.g, a.d) && (0x8000 ≤ a.w || few a) &&
  (airWays a).all fun b => 0xB000 ≤ b.p || lateJumps.contains b
theorem late_ok : lateOk = true := by native_decide

theorem late_facts {a : AirS} (h : lateJumps.contains a = true) :
    (a.w < 0x8000 → few a = true) ∧ ∀ b ∈ airWays a, b.p < 0xB000 → lateJumps.contains b = true := by
  have k := late_ok
  unfold lateOk at k
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 a (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h))
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at this
  exact ⟨fun w => this.1.2.resolve_left (u16_up' w), fun b hb p => (this.2 b hb).resolve_left fun q => u16_absurd p q⟩

/-! ## The set -/

/-- He is on the floor within `n` movements. -/
def Soon : Nat → AirS → Prop
  | 0, _ => False
  | n + 1, a => ∀ b ∈ airWays a, 0xB000 ≤ b.p ∨ Soon n b

inductive Way (c : Foot) : Prop
  | stands (st : c.st = 0) (w : c.air.w = 0)
  | strong (st : c.st ≠ 0) (s : Strong c.air)
  | slips (k : Nat) (st : c.st ≠ 0) (s : Slips k c)
  | waited (st : c.st ≠ 0) (s : lateJumps.contains c.air = true)
  | soon (n : Nat) (st : c.st ≠ 0) (s : Soon n c.air) (place : c.p + 640 * n < 807296)

/-- **The set.** -/
structure Comes (c : Foot) : Prop where
  pull : (c.air.g, c.air.d) ∈ pulls
  way : Way c

/-- **It gives `Brisk`** where the pole's block is near. -/
theorem Comes.brisk {c : Foot} (h : Comes c) (l : Level c) (near : 807296 ≤ c.p) : Brisk c := by
  cases h.way with
  | stands st _ => exact ⟨fun _ k => absurd st k, fun _ k => absurd st k⟩
  | strong _ s =>
    refine ⟨fun a b w p q => (few_brisk (s.few l.fair w (u16_a5b p) ?_)).enters a b w p q, fun a b w p q => (few_brisk (s.few l.fair w q (u16_a0 p))).inside a b w p q⟩
    exact fall_top (l.fair.short w) w p q
  | waited _ s =>
    exact ⟨fun a b w p q => (few_brisk ((late_facts s).1 w)).enters a b w p q, fun a b w p q => (few_brisk ((late_facts s).1 w)).inside a b w p q⟩
  | soon n _ _ place => omega
  | slips k _ s =>
    obtain ⟨f, hf, e⟩ := s.path
    have t := slid_table c.air.d (pulls_d h.pull) f hf k (by have := s.few; omega)
    rw [← e] at t
    have v := s.speed
    unfold slidOk at t
    constructor
    · intro _ _ _ p q
      have t := (Bool.or_eq_true_iff.1 t).resolve_left fun z => u16_absurd (u16_a5b p) (of_decide_eq_true z)
      have t := (Bool.and_eq_true_iff.1 t).2
      rw [ite_eq_left (show (plain c.air).p < 0xA500 from p)] at t
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
      rcases t with (t | t) | ⟨t, t'⟩
      · exact (u16_absurd t q).elim
      · exact ⟨2, quickB_ok (n := 3) (a := c.air) t, .inl (Nat.le_refl _)⟩
      · exact ⟨3, quickB_ok (n := 4) (a := c.air) t, .inr ⟨rfl, by omega⟩⟩
    · intro _ _ _ p q
      have t := (Bool.or_eq_true_iff.1 t).resolve_left fun z => u16_absurd q (of_decide_eq_true z)
      have t := (Bool.and_eq_true_iff.1 t).2
      rw [ite_eq_right (show ¬ (plain c.air).p < 0xA500 from u16_not_lt p)] at t
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
      rcases t with t | ⟨t, t'⟩
      · exact ⟨2, quickB_ok (n := 2) (a := c.air) t, .inl (Nat.le_refl _)⟩
      · exact ⟨3, quickB_ok (n := 3) (a := c.air) t, .inr ⟨rfl, by omega⟩⟩

/-! ## One frame -/

/-- **What is asked of the frame** (for the tick to give). -/
structure Smooth (c c' : Foot) : Prop where
  /-- To the right he goes 2.5 pixels at most. -/
  slide : c'.p ≤ c.p + 640
  /-- Lower down than `$97` there is nothing for his head to bump into. -/
  head : ∀ b : AirS, 0x8000 ≤ b.w → c'.air = bumped b → c'.air ≠ b → b.p ≤ 0x9700
  /-- Off the block's top (row `$A0`) he slips to the left, or stops. -/
  edge : c.st = 0 → 0xA000 ≤ c.air.p → c.air.p < 0xB000 → c'.st ≠ 0 → c'.air = c.air → sv c'.x.v ≤ 0

theorem way_pulls {a b : AirS} (h : b ∈ airWays a) (p : (a.g, a.d) ∈ pulls) : (b.g, b.d) ∈ pulls := by
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  cases f
  · exact p
  · exact pulls_fall p

theorem row_a {p : UInt16} (r : p &&& 0xF00 = 0) (lo : ¬ p ≤ 0x9700) (hi : p < 0xB000) : 0xA000 ≤ p ∧ p - 0xA000 < 256 ∧ 0xA000 + (p - 0xA000) = p := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide
theorem bump_up (w : UInt16) (h : 0x8000 ≤ w) : 0x100 ||| (w &&& 0xFF) ≠ w := by bv_decide

theorem slid_fall (f : UInt16) (d : UInt8) (k : Nat) : (slid f d k).d = d := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- **A frame keeps the set.** -/
theorem Comes.next {c c' : Foot} (h : Comes c) (ok : Round.Sane c.x) (l : Level c) (l' : Level c') (sm : Smooth c c') (w : Round.Walks c c') : Comes c' := by
  cases w with
  | idle a b e _ v =>
    refine ⟨by rw [e]; exact h.pull, ?_⟩
    cases h.way with
    | stands st w => exact .stands (b.trans st) (by rw [e]; exact w)
    | strong st s => exact .strong (by rw [b]; exact st) (by rw [e]; exact s)
    | slips k st s =>
      refine .slips k (by rw [b]; exact st) ⟨s.few, by rw [e]; exact s.path, ?_⟩
      rcases v with v | v
      · rw [v]; exact s.speed
      · rw [v]; show (0 : Int) ≤ _; omega
    | waited st s => exact .waited (by rw [b]; exact st) (by rw [e]; exact s)
    | soon n st s p => exact .soon n (by rw [b]; exact st) (by rw [e]; exact s) (by rw [a]; exact p)
  | @step y m b mv ld fa _ =>
    have speed : c'.x.v = y.v ∨ c'.x.v = 0 := by
      rcases u16_split b.p 0xA500 with k | k
      · exact (ld.high k).2
      · exact (ld.far k).2.2
    have pull : (b.g, b.d) ∈ pulls := by
      cases mv with
      | ground _ _ _ => exact h.pull
      | jump _ _ s0 _ p5 _ =>
        exact (Strong.leap (l.row s0) p5 (l.deep.elim (fun k => u16_b1 k) (·.2.2)) c.x.xa).1.pull
      | flight _ _ _ _ _ _ _ way => exact way_pulls way h.pull
    cases fa with
    | land st e => exact ⟨by rw [e]; exact pull, .stands st (by rw [e]; rfl)⟩
    | bump up st e =>
      have ne : c'.air ≠ b := fun k => bump_up b.w up (congrArg AirS.w (e.symm.trans k))
      exact ⟨by rw [e]; exact pull, .strong st (by rw [e]; exact .high pull (sm.head b up e ne))⟩
    | air e keep =>
      refine ⟨by rw [e]; exact pull, ?_⟩
      by_cases z : c'.st = 0
      · obtain ⟨s0, k⟩ := keep z
        refine .stands z ?_
        rw [e, k]
        cases h.way with
        | stands _ w => exact w
        | strong st _ => exact absurd s0 st
        | slips _ st _ => exact absurd s0 st
        | waited st _ => exact absurd s0 st
        | soon _ st _ _ => exact absurd s0 st
      have deep : b.p < 0xB000 := e ▸ l'.deep.resolve_right fun k => z k.1
      cases mv with
      | ground _ s0 _ =>
        by_cases hi : c.air.p ≤ 0x9700
        · exact .strong z (by rw [e]; exact .high pull hi)
        · obtain ⟨p1, p2, p3⟩ := row_a (l.row s0) hi deep
          refine .slips 0 z ⟨by omega, ⟨(c.air.p - 0xA000).toNat, UInt16.lt_iff_toNat_lt.1 p2, ?_⟩, sm.edge s0 p1 deep z e⟩
          have w0 : c.air.w = 0 := by
            cases h.way with
            | stands _ w => exact w
            | strong st _ => exact absurd s0 st
            | slips _ st _ => exact absurd s0 st
            | waited st _ => exact absurd s0 st
            | soon _ st _ _ => exact absurd s0 st
          rw [e, show (c.air.p - 0xA000).toNat.toUInt16 = c.air.p - 0xA000 from UInt16.ofNat_toNat]
          unfold plain slid
          rw [p3, w0]
      | jump _ _ s0 _ p5 _ => exact .strong z (by rw [e]; exact (Strong.leap (l.row s0) p5 (l.deep.elim (fun k => u16_b1 k) (·.2.2)) c.x.xa).1)
      | flight a5 l3 s0 st0 hi sl hy way =>
        cases h.way with
        | stands k _ => exact absurd k s0
        | strong _ s => exact .strong z (by rw [e]; exact s.move hi sl way)
        | waited _ s => exact .waited z (by rw [e]; exact (late_facts s).2 b way deep)
        | soon n _ s place =>
          cases n with
          | zero => exact s.elim
          | succ n => exact .soon n z (by rw [e]; exact (s b way).resolve_left fun q => u16_absurd deep q) (by have := sm.slide; omega)
        | slips k _ s =>
          obtain ⟨f, hf, q⟩ := s.path
          have cp : c.air.p < 0xB000 := l.deep.resolve_right fun q => s0 q.1
          have t := slid_table c.air.d (pulls_d h.pull) f hf k (by have := s.few; omega)
          rw [← q] at t
          have t := (Bool.or_eq_true_iff.1 t).resolve_left fun q => u16_absurd cp (of_decide_eq_true q)
          have dn : c.air.w < 0x8000 := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).2
          have be : b = airMove c.air true := by simpa [airWays, dn] using way
          have q' : plain b = slid f.toUInt16 c.air.d (k + 1) := by rw [be]; show airMove (plain c.air) true = airMove (slid f.toUInt16 c.air.d k) true; rw [q]
          have bd : b.d = c.air.d := by rw [be]; rfl
          have t := slid_table c.air.d (pulls_d h.pull) f hf (k + 1) (by have := s.few; omega)
          rw [← q'] at t
          have t := (Bool.or_eq_true_iff.1 t).resolve_left fun q => u16_absurd deep (of_decide_eq_true q)
          have few := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1
          have tr := (treads_speed ok (Round.Treads.flight a5 l3 s0 st0 hi sl hy way)).2.2
          have sk := s.speed
          refine .slips (k + 1) z ⟨few, ⟨f, hf, by rw [e, bd]; exact q'⟩, ?_⟩
          rcases speed with v | v
          · rw [v]; omega
          · rw [v]; show (0 : Int) ≤ _; omega

#print axioms Comes.brisk
#print axioms Comes.next
end Smb.Level.Surface.FrontOf

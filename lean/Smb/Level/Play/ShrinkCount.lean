import Smb.Level.Play.Shrink
import Smb.Level.Play.ShrinkPhase
import Smb.Level.Play.ShrinkWake
import Smb.Level.Play.Body

/-!
# When the change of size is over

`Counting r`: he is interrupted, and `$70B` = 0 or its count keeps up with `$747` (`Size`): growing (`$0E` = 9), with a flower (`$C`), or hurt (`$A`). `Area.counts`: a frame from there leaves him in the
same interruption, with `Counting` again; or `$70B` is 0 (so when he is in control again, `$0E` = 8, also if he was hit at once: `$747` = `$C5`, `$C1`, `$C9`, `Counting.done`); or he is on the pole, in a pipe or below the screen
(`$0E` = 3 to 6), which can only come from the hurt frames that run his routine.

`Falls` (his vertical speed and `$1D` are in the usual range) is asked for in those frames only.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
namespace Shrink
open Smb.Level.Play.Idle

def Counting (r : Ram) : Prop :=
  (r 0x0E = 9 ∧ 0xC5 ≤ (r 0x747).toNat ∧ Size 0xF8 r) ∨ (r 0x0E = 0xC ∧ 0xC1 ≤ (r 0x747).toNat ∧ r 0x70B = 0) ∨ (r 0x0E = 0xA ∧ 0xC9 ≤ (r 0x747).toNat ∧ Size 0xF0 r)

/-- At the last frame of an interruption `$70B` is 0; and it is from 39 frames after the change of size began. -/
theorem Counting.done {r : Ram} (h : Counting r) (e : r 0x0E = 9 ∧ (r 0x747).toNat ≤ 0xD1 ∨ r 0x0E = 0xC ∨ r 0x0E = 0xA ∧ (r 0x747).toNat ≤ 0xC9) : r 0x70B = 0 := by
  have three : (r 0x09 &&& 3).toNat ≤ 3 := UInt8.le_iff_toNat_le.1 (show r 0x09 &&& 3 ≤ 3 by generalize r 0x09 = u; bv_decide)
  rcases h with ⟨a, _, s⟩ | ⟨_, _, s⟩ | ⟨a, _, s⟩
  · rcases s with s | ⟨_, _, s, n⟩
    · exact s
    · rcases e with ⟨_, e⟩ | e | ⟨e, _⟩
      · omega
      · rw [a] at e; exact absurd e (by decide)
      · rw [a] at e; exact absurd e (by decide)
  · exact s
  · rcases s with s | ⟨_, _, s, n⟩
    · exact s
    · rcases e with ⟨e, _⟩ | e | ⟨_, e⟩
      · rw [a] at e; exact absurd e (by decide)
      · rw [a] at e; exact absurd e (by decide)
      · omega

/-- What a frame leaves. -/
def CountsOn (r r' : Ram) : Prop := Counting r' ∧ r' 0x0E = r 0x0E ∨ r' 0x70B = 0 ∨ r' 0x0E = 3 ∨ r' 0x0E = 4 ∨ r' 0x0E = 5 ∨ r' 0x0E = 6

/-! ## The count over a frame -/

theorem Front.nat {r p : Ram} (h : Front r p) : (p 0x747).toNat + 1 = (r 0x747).toNat := by
  have := UInt8.le_iff_toNat_le.1 h.two
  have e2 : (2 : UInt8).toNat = 2 := rfl
  have e1 : (1 : UInt8).toNat = 1 := rfl
  rw [h.count, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega))]
  omega

theorem mid_size {t : Nat} {r y : Ram} (h : Size t r) (f : Front r y) : SizeMid t y :=
  h.tick f.nat f.turn (f.same _ (by decide) (by decide) (by decide)) (f.same _ (by decide) (by decide) (by decide))

theorem pic_size {t : Nat} {y r' : Ram} (h : SizeMid t y) (p : Pic y r') (e7 : r' 0x747 = y 0x747) (e9 : r' 0x09 = y 0x09) : Size t r' := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · rcases p with p | ⟨p, _⟩ | ⟨p, _⟩
    · exact .inl p.2
    · rw [h] at p; exact absurd p (by decide)
    · rw [h] at p; exact absurd p (by decide)
  · rcases p with ⟨p, _⟩ | ⟨_, n, b, d⟩ | ⟨_, n, ⟨lt, d, b⟩ | ⟨_, _, b⟩⟩
    · rw [h1] at p; exact absurd p (by decide)
    · rw [ite_eq_right n] at h3
      exact .inr ⟨b, by rw [e7]; exact h2, by rw [d, e7, e9]; exact h3, by rw [d]; exact h4⟩
    · rw [ite_eq_left n] at h3
      have l := UInt8.lt_iff_toNat_lt.1 lt
      have n9 : (9 : UInt8).toNat = 9 := rfl
      have s : (y 0x70D + 1).toNat = (y 0x70D).toNat + 1 := by
        rw [UInt8.toNat_add]
        have e1 : (1 : UInt8).toNat = 1 := rfl
        omega
      have z : (0 : UInt8).toNat = 0 := rfl
      exact .inr ⟨b, by rw [e7]; exact h2, by rw [d, e7, e9, n, s, z]; omega, by rw [d, s]; omega⟩
    · exact .inl b

/-! ## The frames that do not run his routine -/

theorem to_ends {hints : String} {st l : Cells} {m : Follow} (ok : frontOk hints st m 0xAEF6 0xF9 l = true) (hp : plainly l = true) (hs : ∀ d ∈ Idle.early :: st, d.1 ∈ idleM.held)
    {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ Idle.early :: st, d.2.mem (c.p.ram d.1) = true)
    (sl : ∀ p y, Front c.p.ram p → m.Still p y → (∀ d ∈ l, d.2.mem (y d.1) = true) → Sleeps y) :
    Thru passing.spec [] c (passing.Ran (fun r r' => Paused r r' ∨ ∃ p y, Front r p ∧ m.Still p y ∧ (∀ d ∈ l, d.2.mem (y d.1) = true) ∧ Ends y r') c.p.ram) := by
  refine (front ok hp hs h hf h2 mem hst).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, p, f, k⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
  have cl : ∀ d ∈ l, d.2.mem (c1.p.ram d.1) = true := fun d hd => m1.cells d (List.mem_append_left _ hd)
  exact (ends (m1.with (l' := []) (by simp)) (sl p _ f k cl)).mono fun c2 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (s1 i hi), .inr ⟨p, _, f, k, cl, R.rel⟩⟩

/-- In control again, or hit again: `$70B` stays 0. -/
theorem to_wake {hints : String} {st : Cells} (ok : frontOk hints st wakeM 0xAEF6 0xF9 awakeC = true) (hs : ∀ d ∈ Idle.early :: st, d.1 ∈ idleM.held)
    {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ Idle.early :: st, d.2.mem (c.p.ram d.1) = true) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru passing.spec [] c (passing.Ran (fun r r' => Paused r r' ∨ r' 0x70B = 0) c.p.ram) := by
  refine (front ok (by decide) hs h hf h2 mem hst).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, p, f, k⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
  have cl : ∀ d ∈ awakeC, d.2.mem (c1.p.ram d.1) = true := fun d hd => m1.cells d (List.mem_append_left _ hd)
  have b1 : c1.p.ram 0x70B = 0 := by simpa [VS.mem] using cl (0x70B, .set [0]) (by simp [awakeC])
  have e1 : c1.p.ram 0x746 = 0 := by
    rw [k.1 0x746 (by decide), f.same 0x746 (by decide) (by decide) (by decide)]
    simpa [Idle.early, VS.mem] using hst Idle.early (by simp)
  have d1 : c1.p.ram 0x7F8 = c.p.ram 0x7F8 := (k.1 0x7F8 (by decide)).trans (f.same 0x7F8 (by decide) (by decide) (by decide))
  refine (leg (m := onlyM) (js := []) foes8_ok (by decide) (by decide) (by simp) (m1.with (l' := Idle.early :: awakeC) fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [Idle.early, VS.mem, e1]
    · exact cl d hd)).bind fun c2 ⟨m2, s2, t2⟩ => ?_
  have o2 : ∀ i ∈ onlyM.held, c2.p.ram i = c1.p.ram i := t2.2.1
  refine (leg (m := onlyM) (js := []) look8_ok (by decide) (by decide) (by simp) (m2.with (l' := [(0x70B, .set [0])]) fun d hd => by
    rw [List.mem_singleton.1 hd]; simp [VS.mem, o2 0x70B (by decide), b1])).bind fun c3 ⟨m3, s3, t3⟩ => ?_
  have o3 : ∀ i ∈ onlyM.held, c3.p.ram i = c1.p.ram i := fun i hi => (t3.2.1 i hi).trans (o2 i hi)
  refine (last_leg (m := onlyM) (js := restJs onlyM) rest8_ok rest_free (m3.with (l' := [Idle.hundreds, Idle.early, (0x70B, .set [0])]) fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · show hundreds.2.mem (c3.p.ram 0x7F8) = true
      rw [o3 0x7F8 (by decide), d1]; exact h1
    · simp [Idle.early, VS.mem, o3 0x746 (by decide), e1]
    · simp [VS.mem, o3 0x70B (by decide), b1])).mono fun c4 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (((R.same i hi).trans (s3 i hi)).trans (s2 i hi)).trans (s1 i hi), .inr ?_⟩
  refine Trip.run (Q := fun u => u 0x70B = 0) (fun y k => ?_) (fun j hj x y z q ef k => ?_) R.rel
  · rw [k.1 0x70B (by decide), o3 0x70B (by decide)]; exact b1
  · rw [rest_mode j hj] at k
    rw [k.1 0x70B (by decide), rest_eff j hj ef 0x70B (by simp)]; exact q

/-! ## Hurt, and the picture is done: he moves -/

theorem step_piece {c : Plan.Core} (h : Mid 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) c) (zero : c.p.ram 0x70B = 0) (fl : Falls c.p.ram) :
    Thru passing.spec [] c fun c' => Mid 0xB15A 0xF7 (hurtC [0] ++ homeC) c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      (c'.p.ram 0x1D = 0 ∨ c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧ ∀ i ∈ still, inRanges moveRanges i = false → c'.p.ram i = c.p.ram i := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have h' : Mid 0xB0E9 0xF7 (hurtC [0] ++ homeC) c := h.with fun d hd => by
    simp only [hurtC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact k _ (by simp [hurtC])
    · exact k _ (by simp [hurtC])
    · simp [VS.mem, zero]
    · exact k _ (by simp [homeC])
    · exact k _ (by simp [homeC])
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  refine (leg (m := stillM) (js := [(.must, stepJ, stillM)]) step_leg (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
  obtain ⟨p, s, k1, z, t⟩ := Trip.must t
  have z : Stepped p s := z
  have pe : ∀ i ∈ still, p i = c.p.ram i := k1.1
  have fp : Falls p := fl.congr fun i hi => pe i (by revert i; decide)
  have lt : ∀ i ∈ still, i < 0x800 := by decide
  refine ⟨?_, fun i hi m => ((t.2.1 i hi).trans (z.same i (lt i hi) m)).trans (pe i hi)⟩
  have ag := z.agree ⟨fp.state, Fall.walks z.dry fp ((pe 0x70B (by decide)).trans zero)⟩
  rw [t.2.1 0x1D (by decide), ag 0x1D (by decide), moveRam_eq]
  exact (move_falls' z.dry fp (by rw [pe 0x0E (by decide), eA]; decide)).state

/-! ## All of them -/

theorem count_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (k : Counting c.p.ram) (fl : c.p.ram 0x0E = 0xA → (c.p.ram 0x747).toNat ≤ 0xF0 → Falls c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) : Thru passing.spec [] c (passing.Ran CountsOn c.p.ram) := by
  have idle {r r' : Ram} (k : Counting r) (e : Paused r r') : CountsOn r r' := by
    have e' : ∀ i ∈ Smb.Level.Play.tells, r' i = r i := fun i hi => e i (by revert i; decide)
    have eE := e 0x0E (by decide)
    refine .inl ⟨?_, eE⟩
    unfold Counting
    rw [eE, e 0x747 (by decide), e 0x70B (by decide)]
    rcases k with ⟨a, b, s⟩ | ⟨a, b, s⟩ | ⟨a, b, s⟩
    · exact .inl ⟨a, b, s.congr e' (.inr (e _ (by decide)))⟩
    · exact .inr (.inl ⟨a, b, s⟩)
    · exact .inr (.inr ⟨a, b, s.congr e' (.inr (e _ (by decide)))⟩)
  have cover {e : UInt8} {p : UInt8 → Bool} {u : UInt8} (a : c.p.ram 0x0E = e) (b : p (c.p.ram 0x747) = true) (z : c.p.ram 0x70B = u) :
      ∀ d ∈ Idle.early :: [(0x0E, .set [e]), (0x747, bytes p), (0x70B, .set [u])], d.2.mem (c.p.ram d.1) = true := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, a]
    · exact mem_bytes.2 b
    · simp [VS.mem, z]
  have once {e v : UInt8} (a : c.p.ram 0x0E = e) (b : c.p.ram 0x747 = v) (z : c.p.ram 0x70B = 0) : ∀ d ∈ Idle.early :: onceC e v, d.2.mem (c.p.ram d.1) = true := fun d hd => by
    simp only [onceC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, a]
    · simp [VS.mem, b]
    · simp [VS.mem, z]
  have hi := (c.p.ram 0x747).toNat_lt
  have byte {v : UInt8} (e : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 e
  -- a sleeping frame that keeps the cells of `L`
  have sleeps {m : Follow} {l : Cells} {e : UInt8} (he : e ∈ ([3, 4, 6, 9, 0xA, 0xC] : List UInt8)) (a : c.p.ram 0x0E = e) (lo : 0xC2 ≤ (c.p.ram 0x747).toNat)
      (hm : ∀ i ∈ ([0x0E, 0x747, 0x746, 0x7F8] : List UInt16), i ∈ m.held) (size : ∀ p y, Front c.p.ram p → m.Still p y → (∀ d ∈ l, d.2.mem (y d.1) = true) → y 0x70B = 0 ∨ y 0x70B = 1) :
      ∀ p y, Front c.p.ram p → m.Still p y → (∀ d ∈ l, d.2.mem (y d.1) = true) → Sleeps y := fun p y f k cl => by
    have n := f.nat
    refine ⟨?_, size p y f k cl, ?_, ?_, ?_, ?_⟩
    · rw [k.1 0x0E (hm _ (by simp)), f.same 0x0E (by decide) (by decide) (by decide), a]; exact he
    · rw [k.1 0x747 (hm _ (by simp))]; exact UInt8.le_iff_toNat_le.2 (show 0xC1 ≤ _ by omega)
    · rw [k.1 0x747 (hm _ (by simp))]; exact UInt8.le_iff_toNat_le.2 (show _ ≤ 0xFE by omega)
    · rw [k.1 0x746 (hm _ (by simp)), f.same 0x746 (by decide) (by decide) (by decide)]; exact h0
    · rw [k.1 0x7F8 (hm _ (by simp)), f.same 0x7F8 (by decide) (by decide) (by decide)]; exact h1
  have ran {P : Ram → Ram → Prop} (t : Thru passing.spec [] c (passing.Ran P c.p.ram)) (q : ∀ r', P c.p.ram r' → CountsOn c.p.ram r') : Thru passing.spec [] c (passing.Ran CountsOn c.p.ram) :=
    t.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, q _ R.rel⟩
  -- the end of a frame with `stillM`
  have still_end {t : Nat} {p y r' : Ram} (s : Size t c.p.ram) (f : Front c.p.ram p) (k : stillM.Still p y) (e : Ends y r') (h4 : c.p.ram 0x0E ≠ 4) :
      Size t r' ∧ r' 0x0E = c.p.ram 0x0E ∧ (r' 0x747).toNat + 1 = (c.p.ram 0x747).toNat := by
    have f := f.of (q := y) k.1
    refine ⟨pic_size (mid_size s f) e.pic (e.same _ (by decide)) (e.same _ (by decide)), ?_, by rw [e.same 0x747 (by decide)]; exact f.nat⟩
    have eE := f.same 0x0E (by decide) (by decide) (by decide)
    rcases e.task with t | ⟨t, _⟩
    · exact t.trans eE
    · exact absurd (eE.symm.trans t) h4
  have begun {t : Nat} {p y r' : Ram} (f : Front c.p.ram p) (k : growM.Still p y) (cl : ∀ d ∈ beginC, d.2.mem (y d.1) = true) (e : Ends y r') (h4 : c.p.ram 0x0E ≠ 4)
      (at_ : (c.p.ram 0x747).toNat = t + 1) : Size t r' ∧ r' 0x0E = c.p.ram 0x0E ∧ (r' 0x747).toNat = t := by
    have n := f.nat
    have y7 := k.1 0x747 (by decide)
    have b : y 0x70B = 1 := by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])
    have d : y 0x70D = 0 := by simpa [VS.mem] using cl (0x70D, .set [0]) (by simp [beginC])
    have z : (0 : UInt8).toNat = 0 := rfl
    refine ⟨pic_size (.inr ⟨b, by rw [y7]; omega, ?_, by rw [d, z]; omega⟩) e.pic (e.same _ (by decide)) (e.same _ (by decide)), ?_, by rw [e.same 0x747 (by decide), y7]; omega⟩
    · rw [d, y7, z]
      by_cases four : y 0x09 &&& 3 = 0
      · rw [ite_eq_left four]; omega
      · rw [ite_eq_right four]
        have : (y 0x09 &&& 3).toNat ≠ 0 := fun h => four (UInt8.toNat_inj.1 h)
        omega
    · have eE := (k.1 0x0E (by decide)).trans (f.same 0x0E (by decide) (by decide) (by decide))
      rcases e.task with t | ⟨t, _⟩
      · exact t.trans eE
      · exact absurd (eE.symm.trans t) h4
  have k0 := k
  rcases k with ⟨a, b, s⟩ | ⟨a, b, s⟩ | ⟨a, b, s⟩
  · have n4 : c.p.ram 0x0E ≠ 4 := by rw [a]; decide
    by_cases last : (c.p.ram 0x747).toNat = 0xC5
    · exact ran (to_wake wake9_ok (by decide) h hf h2 mem (once a (byte last) (k0.done (.inl ⟨a, by omega⟩))) h1) fun r' q => q.elim (idle k0) fun q => .inr (.inl q)
    have fin {r' : Ram} (q : Size 0xF8 r' ∧ r' 0x0E = c.p.ram 0x0E ∧ 0xC5 ≤ (r' 0x747).toNat) : CountsOn c.p.ram r' := .inl ⟨.inl ⟨q.2.1.trans a, q.2.2, q.1⟩, q.2.1⟩
    rcases s with z | ⟨z, top, s'⟩
    · by_cases big : (c.p.ram 0x747).toNat = 0xF9
      · refine ran (to_ends begin9_ok (by decide) (by decide) h hf h2 mem (once a (byte big) z) (sleeps (by decide) a (by omega) (by decide) fun p y f k cl => .inr (by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])))) ?_
        rintro r' (q | ⟨p, y, f, k, cl, e⟩)
        · exact idle k0 q
        · have q := begun f k cl e n4 big
          exact fin ⟨q.1, q.2.1, by omega⟩
      · refine ran (to_ends stay9_ok (by decide) (by decide) h hf h2 mem (cover a (by
            simp only [within, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
            exact ⟨⟨UInt8.le_iff_toNat_le.2 (show 0xC6 ≤ _ by omega), UInt8.le_iff_toNat_le.2 (show _ ≤ 0xFF by omega)⟩, fun e => big (by rw [e]; rfl)⟩) z)
          (sleeps (by decide) a (by omega) (by decide) fun p y f k _ => .inl (by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact z))) ?_
        rintro r' (q | ⟨p, y, f, k, cl, e⟩)
        · exact idle k0 q
        · have q := still_end (t := 0xF8) (.inl z) f k e n4
          exact fin ⟨q.1, q.2.1, by omega⟩
    · refine ran (to_ends grown_ok (by decide) (by decide) h hf h2 mem (cover a (within_iff.2 ⟨show 0xC6 ≤ _ by omega, top⟩) z)
        (sleeps (by decide) a (by omega) (by decide) fun p y f k _ => .inr (by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact z))) ?_
      rintro r' (q | ⟨p, y, f, k, cl, e⟩)
      · exact idle k0 q
      · have q := still_end (t := 0xF8) (.inr ⟨z, top, s'⟩) f k e n4
        exact fin ⟨q.1, q.2.1, by omega⟩
  · have n4 : c.p.ram 0x0E ≠ 4 := by rw [a]; decide
    by_cases last : (c.p.ram 0x747).toNat = 0xC1
    · exact ran (to_wake wakeC_ok (by decide) h hf h2 mem (once a (byte last) s) h1) fun r' q => q.elim (idle k0) fun q => .inr (.inl q)
    refine ran (to_ends stayC_ok (by decide) (by decide) h hf h2 mem (cover a (within_iff.2 ⟨show 0xC2 ≤ _ by omega, show _ ≤ 0xFF by omega⟩) s)
      (sleeps (by decide) a (by omega) (by decide) fun p y f k _ => .inl (by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact s))) ?_
    rintro r' (q | ⟨p, y, f, k, cl, e⟩)
    · exact idle k0 q
    · have yb : y 0x70B = 0 := by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact s
      rcases e.pic with p | ⟨p, _⟩ | ⟨p, _⟩
      · exact .inr (.inl p.2)
      · rw [yb] at p; exact absurd p (by decide)
      · rw [yb] at p; exact absurd p (by decide)
  · have n4 : c.p.ram 0x0E ≠ 4 := by rw [a]; decide
    by_cases last : (c.p.ram 0x747).toNat = 0xC9
    · exact ran (to_wake wakeA_ok (by decide) h hf h2 mem (once a (byte last) (k0.done (.inr (.inr ⟨a, by omega⟩)))) h1) fun r' q => q.elim (idle k0) fun q => .inr (.inl q)
    have fin {r' : Ram} (q : Size 0xF0 r' ∧ r' 0x0E = c.p.ram 0x0E ∧ 0xC9 ≤ (r' 0x747).toNat) : CountsOn c.p.ram r' := .inl ⟨.inr (.inr ⟨q.2.1.trans a, q.2.2, q.1⟩), q.2.1⟩
    by_cases big : (c.p.ram 0x747).toNat ≤ 0xF0
    · -- his routine runs
      have fl := fl a big
      have cells : ∀ d ∈ Idle.early :: shrinkC [0, 1], d.2.mem (c.p.ram d.1) = true := fun d hd => by
        simp only [shrinkC, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · simp [Idle.early, VS.mem, h0]
        · simp [VS.mem, a]
        · exact mem_bytes.2 (within_iff.2 ⟨by show 0xCA ≤ (c.p.ram 0x747).toNat; omega, big⟩)
        · rcases s with s | ⟨s, _⟩ <;> simp [VS.mem, s]
      rcases s with z | ⟨z, top, s'⟩
      · refine (front front_ok (by decide) (by decide) h hf h2 mem cells).bind fun c1 R => ?_
        rcases R with R | ⟨m1, s1, p, f, k⟩
        · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, idle k0 R.rel⟩
        have f := f.of (q := c1.p.ram) k.1
        have e (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) := f.same i hi a b
        have z1 := (e 0x70B (by decide) (by decide) (by decide)).trans z
        refine (step_piece m1 z1 (fl.congr fun i hi => e i (by revert i; decide) (by revert i; decide) (by revert i; decide))).bind fun c2 ⟨m2, s2, st2, o2⟩ => ?_
        refine (behind (by decide) m2 st2 (by rw [o2 0x746 (by decide) (by decide), e 0x746 (by decide) (by decide) (by decide)]; exact h0)
          (by rw [o2 0x7F8 (by decide) (by decide), e 0x7F8 (by decide) (by decide) (by decide)]; exact h1)).mono fun c3 R =>
            ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), ?_⟩
        have b2 : c2.p.ram 0x70B = 0 := (o2 0x70B (by decide) (by decide)).trans z1
        rcases R.rel.pic with p | ⟨p, _⟩ | ⟨p, _⟩
        · exact .inr (.inl p.2)
        · rw [b2] at p; exact absurd p (by decide)
        · rw [b2] at p; exact absurd p (by decide)
      · refine ran (shrink_body h hf h2 mem ⟨a, z, UInt8.le_iff_toNat_le.2 (show 0xCA ≤ _ by omega), UInt8.le_iff_toNat_le.2 big, fl.state⟩ h0 h1) fun r' q => ?_
        cases q with
        | paused same => exact idle k0 same
        | runs p s f m q =>
          have sm : ∀ i ∈ ([0x747, 0x09, 0x70B, 0x70D, 0x0E] : List UInt16), s i = p i := fun i hi => m.other i (by revert i; decide) (by revert i; decide)
          have size : SizeMid 0xF0 s := by
            have k := mid_size (t := 0xF0) (.inr ⟨z, top, s'⟩) f
            unfold SizeMid at k ⊢
            rw [sm 0x747 (by simp), sm 0x09 (by simp), sm 0x70B (by simp), sm 0x70D (by simp)]; exact k
          have r7 : (r' 0x747).toNat + 1 = (c.p.ram 0x747).toNat := by
            rw [q.kept 0x747 (by decide), sm 0x747 (by simp)]; exact f.nat
          have sz := pic_size size q.pic (q.kept _ (by decide)) (q.kept _ (by decide))
          rcases q.goes with g | g | g | g
          · rcases g.task with t | ⟨t, _⟩ | ⟨t, _⟩
            · exact fin ⟨sz, t.trans a.symm, by omega⟩
            · exact .inr (.inr (.inl t))
            · exact .inr (.inr (.inr (.inr (.inr t))))
          · exact .inr (.inr (.inr (.inl g)))
          · exact .inr (.inr (.inr (.inr (.inl g))))
          · exact .inr (.inr (.inr (.inr (.inr g))))
    · have z : c.p.ram 0x70B = 0 := by
        rcases s with s | ⟨_, s, _⟩
        · exact s
        · exact absurd s big
      by_cases first : (c.p.ram 0x747).toNat = 0xF1
      · refine ran (to_ends beginA_ok (by decide) (by decide) h hf h2 mem (once a (byte first) z) (sleeps (by decide) a (by omega) (by decide) fun p y f k cl => .inr (by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])))) ?_
        rintro r' (q | ⟨p, y, f, k, cl, e⟩)
        · exact idle k0 q
        · have q := begun f k cl e n4 first
          exact fin ⟨q.1, q.2.1, by omega⟩
      · refine ran (to_ends stayA_ok (by decide) (by decide) h hf h2 mem (cover a (within_iff.2 ⟨show 0xF2 ≤ _ by omega, show _ ≤ 0xFF by omega⟩) z)
          (sleeps (by decide) a (by omega) (by decide) fun p y f k _ => .inl (by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact z))) ?_
        rintro r' (q | ⟨p, y, f, k, cl, e⟩)
        · exact idle k0 q
        · have q := still_end (t := 0xF0) (.inl z) f k e n4
          exact fin ⟨q.1, q.2.1, by omega⟩

end Shrink
open Shrink

/-- **`$70B` over one frame of an interruption**, in any area that fits `clock`. -/
theorem Area.counts {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (k : Counting c.p.ram) (fl : c.p.ram 0x0E = 0xA → (c.p.ram 0x747).toNat ≤ 0xF0 → Falls c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ CountsOn c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  passing_tick e fun _ h hf er => count_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ k) (er ▸ fl) (er ▸ h0) (er ▸ hundred t.digits h100)

#print axioms Area.counts
end Smb.Level.Play

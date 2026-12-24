import Smb.Level.Surface.PoleRound

/-!
# In front of the pole's base block, one step

At `$CE` = `$A5` or lower down the pole's own tiles are out of his reach and the base block stops him. It does not only push him back: while he falls beside it, with his feet in its row (`$A5` to `$AF`),
the ROM pushes him by a pixel in the direction of `$45` (`$DD5B`, `jmp ImpedePlayerMove`), and with speed 0 and `$45` = 2 that is to the **right**, into the block. So how far he gets hangs on how many
frames he falls in that row. With 3 of them or fewer he stays short of pixel 3159.75.

* `quick n a`: from `a` he falls to the floor (`$B0`) in `n + 1` movements or fewer.
* `Brisk c`: the premise. He falls through the block's row in 3 frames at most; or in 4, and then he is slow to the right (as one is who has just slipped off the block's top).
* `Low c`: where he can be behind pixel 3156 at `$A5` or lower down, and that he is not on his way to the right there.
* `Front.next`: a frame keeps it. That he does not rise at `$A5` to `$A7` at pixels 3158 and 3159 is `Round.Inv.no_grab`.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

def quick : Nat → AirS → Prop
  | 0, a => 0xB000 ≤ (airMove a true).p
  | n + 1, a => 0xB000 ≤ (airMove a true).p ∨ quick n (airMove a true)

/-- He does not move to the right. -/
def Back (v : UInt8) : Prop := v = 0 ∨ 0x80 ≤ v

/-- **How he comes down beside the block.** In its row (`inside`), or in the frame that brings him there (`enters`). -/
structure Brisk (c : Foot) : Prop where
  enters : c.p < 807936 → c.st ≠ 0 → c.air.w < 0x8000 → c.air.p < 0xA500 → 0xA500 ≤ (airMove c.air true).p → ∃ n, quick (n + 1) c.air ∧ (n ≤ 2 ∨ n = 3 ∧ sv c.x.v ≤ 10)
  inside : c.p < 807936 → c.st ≠ 0 → c.air.w < 0x8000 → 0xA500 ≤ c.air.p → c.air.p < 0xB000 → ∃ n, quick n c.air ∧ (n ≤ 2 ∨ n = 3 ∧ sv c.x.v ≤ 12)

/-- **Behind pixel 3156 at `$A5` or lower down.** 808896 is pixel 3159.75. -/
inductive Low (c : Foot) : Prop
  | falls (w : c.air.w < 0x8000) (p : c.air.p < 0xB000) (back : Back c.x.v) (n : Nat) (few : n ≤ 2) (soon : quick n c.air) (place : c.p + 288 * n < 808896)
  | stands (p : 0xB000 ≤ c.air.p) (back : Back c.x.v) (place : c.p < 808896)
  | rises (w : 0x8000 ≤ c.air.w) (back : Back c.x.v) (place : c.p < 808896)
  /-- The second frame of a fast jump: the block does not stop him there. -/
  | second (st : c.st ≠ 0) (a : c.air ∈ airWays f1) (place : c.p < 808448)

def Front (c : Foot) : Prop := 807936 ≤ c.p → 0xA500 ≤ c.air.p → Low c

/-! ## His speed -/

theorem speed_table : (speeds.all fun v => speeds.all fun w => !(fricOk v w || fricOk 0 w) || decide (sv w ≤ max (sv v) 0 + 2)) = true := by native_decide

theorem gains {v w : UInt8} (hv : speedOkB v = true) (hw : speedOkB w = true) (h : (fricOk v w || fricOk 0 w) = true) : sv w ≤ max (sv v) 0 + 2 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 speed_table v (speed_mem hv)) w (speed_mem hw)
  simpa [h] using this

theorem sv_most : ∀ {v : UInt8}, speedOkB v = true → sv v ≤ 40 := by
  have t : (speeds.all fun v => decide (sv v ≤ 40)) = true := by native_decide
  intro v h; simpa using List.all_eq_true.1 t v (speed_mem h)

theorem Back.sv {v : UInt8} (h : Back v) : sv v ≤ 0 := by
  unfold Smb.Exec.PoleBase.sv
  rcases h with rfl | h
  · decide
  · have a := UInt8.le_iff_toNat_le.1 h
    have b := v.toNat_lt
    rw [ite_eq_right (fun k => absurd (UInt8.lt_iff_toNat_lt.1 k) (Nat.not_lt.2 a))]
    omega

/-- **One movement**: at most 2.5 pixels, and at most an eighth of a pixel more than before. -/
theorem treads_speed {c : Foot} (ok : Round.Sane c.x) {y : X} {m : Int} {b : AirS} (h : Round.Treads c y m b) :
    m = c.p + 16 * sv y.v ∧ sv y.v ≤ 40 ∧ sv y.v ≤ max (sv c.x.v) 0 + 2 := by
  obtain ⟨r, e⟩ := Round.treads_ran ok h
  refine ⟨e, sv_most r.speed, ?_⟩
  have air {st lr area ab timer sb coll : UInt8} (n : st ≠ 0) (hy : y = stepX c.x st lr area ab timer 8 sb coll) : sv y.v ≤ max (sv c.x.v) 0 + 2 := by
    rcases (air_sp c.x st lr sb ab timer coll area n ok.speed y hy).2 with ⟨k, _⟩ | ⟨k, _⟩
    · rw [k]; omega
    · exact gains ok.speed r.speed (by rw [k]; rfl)
  cases h with
  | ground a _ hy => exact gains ok.speed r.speed (ground_sp c.x _ _ _ _ _ _ ok.speed y hy).1
  | jump _ _ _ n _ hy => exact air n hy
  | flight _ _ _ n _ _ hy _ => exact air n hy

/-! ## The block -/

/-- `base` left of the pole's middle. -/
theorem base_left {px : Int} (h : px < 3160) (low feet up : Bool) (v : UInt8) (r : Bool) :
    base px low feet up v r = if feet && !up && decide (3156 ≤ px) then push r v else if low && decide (3155 ≤ px) then push true v else (0, false) := by
  have a : risesOn px up = up := by unfold risesOn; cases up <;> simp; omega
  have b : decide (px ≤ 3180) = true := decide_eq_true (by omega)
  have d : decide (px ≤ 3170) = true := decide_eq_true (by omega)
  have e : decide (3166 ≤ px) = false := decide_eq_false (by omega)
  unfold base; rw [a, b, d, e]; simp

theorem sv_pos {v : UInt8} (h : 0 < sv v) : v < 128 ∧ v ≠ 0 := by
  unfold sv at h
  have := v.toNat_lt
  split at h
  · rename_i k; exact ⟨k, fun e => by subst e; exact absurd h (by decide)⟩
  · omega
theorem sv_neg {v : UInt8} (h : sv v < 0) : 0x80 ≤ v := by
  unfold sv at h
  split at h
  · omega
  · rename_i k; bv_decide
theorem sv_zero {v : UInt8} (h : sv v = 0) : v = 0 := by
  unfold sv at h
  have := v.toNat_lt
  split at h
  · exact UInt8.toNat_inj.1 (by show v.toNat = 0; omega)
  · omega

/-- **What the block does to his place and speed**, left of pixel 3160. -/
theorem _root_.Smb.Level.Surface.Lands.left {y : X} {m : Int} {b : AirS} {c : Foot} (h : Lands y m b c) (low : 0xA500 ≤ b.p) (lo : 802816 ≤ m) (hi : m < 808960) :
    (0 < sv y.v → (c.p = m ∧ (c.x.v = y.v ∨ c.x.v = 0) ∧ (m < 807680 ∨ m < 807936 ∧ b.p < 0xA800 ∨ 0x8000 ≤ b.w ∧ b.p < 0xA800)) ∨ (c.p = m - 256 ∧ c.x.v = 0)) ∧
    (sv y.v ≤ 0 → Back c.x.v ∧ (c.p ≤ m ∨ b.w < 0x8000 ∧ b.p < 0xB000 ∧ 807936 ≤ m ∧ c.p = m + 256)) := by
  have n := h.near low (by omega) (by omega)
  rw [base_left (by omega)] at n
  obtain ⟨n1, n2⟩ := n
  have e8 : decide (0x8000 ≤ b.w) = !decide (b.w < 0x8000) := by
    by_cases k : b.w < 0x8000
    · rw [decide_eq_true k, not_up k]; rfl
    · rw [decide_eq_false k, decide_eq_true (u16_dn k)]; rfl
  constructor
  · intro pos
    obtain ⟨p1, p0⟩ := sv_pos pos
    have r : rightOf y = true := by unfold rightOf dir; rw [ite_eq_right p0]; exact decide_eq_true p1
    have P : push true y.v = (-1, true) := by unfold push; rw [ite_eq_left rfl, ite_eq_left p1]
    rw [r, P] at n1 n2
    split at n1
    · rename_i k; rw [ite_eq_left k] at n2
      exact .inr ⟨by rw [n1]; show m + 256 * (-1) = _; omega, n2.elim id id⟩
    · rename_i k; rw [ite_eq_right k] at n2
      split at n1
      · rename_i k'; rw [ite_eq_left k'] at n2
        exact .inr ⟨by rw [n1]; show m + 256 * (-1) = _; omega, n2.elim id id⟩
      · rename_i k'; rw [ite_eq_right k'] at n2
        refine .inl ⟨by rw [n1]; show m + 256 * 0 = _; omega, n2, ?_⟩
        by_cases a : m < 807680
        · exact .inl a
        have a1 : decide (3155 ≤ m / 256) = true := decide_eq_true (by omega)
        rw [a1, Bool.and_true, decide_eq_true_eq] at k'
        have lt := u16_lt k'
        by_cases w : m < 807936
        · exact .inr (.inl ⟨w, lt⟩)
        have a2 : decide (3156 ≤ m / 256) = true := decide_eq_true (by omega)
        rw [a2, Bool.and_true, e8, decide_eq_true (u16_b0 lt), Bool.true_and, Bool.not_not, decide_eq_true_eq] at k
        exact .inr (.inr ⟨u16_dn k, lt⟩)
  · intro neg
    have bk : Back y.v := by
      rcases Int.lt_or_eq_of_le neg with k | k
      · exact .inr (sv_neg k)
      · exact .inl (sv_zero k)
    have P : push true y.v = (-1, true) ∨ push true y.v = (0, false) := by unfold push; rw [ite_eq_left rfl]; split <;> simp
    have Q : push false y.v = (1, true) ∨ push false y.v = (0, false) := by unfold push; rw [ite_eq_right (by decide)]; split <;> simp
    have stop {s : Bool} (k : c.x.v = (if s = true then 0 else y.v) ∨ c.x.v = 0) : Back c.x.v := by
      rcases k with k | k
      · cases s
        · rw [k]; exact bk
        · rw [k]; exact .inl rfl
      · rw [k]; exact .inl rfl
    refine ⟨stop n2, ?_⟩
    split at n1
    · rename_i k
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
      have w : b.w < 0x8000 := by have := k.1.2; rw [e8] at this; simpa using this
      cases rr : rightOf y <;> rw [rr] at n1
      · rcases Q with q | q <;> rw [q] at n1
        · exact .inr ⟨w, k.1.1, by omega, by rw [n1]; show m + 256 * 1 = _; omega⟩
        · exact .inl (by rw [n1]; show m + 256 * 0 ≤ _; omega)
      · rcases P with q | q <;> rw [q] at n1
        · exact .inl (by rw [n1]; show m + 256 * (-1) ≤ _; omega)
        · exact .inl (by rw [n1]; show m + 256 * 0 ≤ _; omega)
    · split at n1
      · rcases P with q | q <;> rw [q] at n1
        · exact .inl (by rw [n1]; show m + 256 * (-1) ≤ _; omega)
        · exact .inl (by rw [n1]; show m + 256 * 0 ≤ _; omega)
      · exact .inl (by rw [n1]; show m + 256 * 0 ≤ _; omega)

/-! ## His height -/

/-- **How he comes to `$A5` or lower down.** -/
inductive Comes5 (c : Foot) (b : AirS) : Prop
  | floor (p : 0xB000 ≤ b.p)
  | falls (p : b.p < 0xB000) (w : b.w < 0x8000) (st : c.st ≠ 0) (cw : c.air.w < 0x8000) (cp : c.air.p < 0xB000) (e : b = airMove c.air true)
  | rises (p : b.p < 0xB000) (w : 0x8000 ≤ b.w) (a : 0xA800 ≤ b.p)
  | second (p : b.p < 0xA800) (w : 0x8000 ≤ b.w) (a : b ∈ airWays f1)

theorem treads_height {c : Foot} (inv : Round.Inv c) (l : Level c) {y : X} {m : Int} {b : AirS} (h : Round.Treads c y m b) (low : 0xA500 ≤ b.p) :
    Comes5 c b ∧ ¬ (c.st ≠ 0 ∧ c.air ∈ airWays f1) := by
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases h with
  | ground _ s0 _ =>
    refine ⟨?_, fun k => k.1 s0⟩
    exact .floor (l.deep.elim (fun k => (row_a5 (l.row s0) low k).elim) (·.2.1))
  | jump _ _ s0 _ p5 _ =>
    refine ⟨?_, fun k => k.1 s0⟩
    rcases u16_split c.air.p 0xA500 with k | k
    · exact (u16_absurd (leap_up p5 k c.x.xa) low).elim
    · have fl := l.deep.elim (fun z => (row_a5 (l.row s0) k z).elim) (·.2)
      have := leap_floor fl.1 fl.2 c.x.xa
      split at this
      · rw [this]; exact .rises h2 h3 h1
      · have u := (H3 _ this).1; exact .rises u.2.1 u.2.2 u.1
  | flight _ _ s0 _ hi slow _ way =>
    have cp : c.air.p < 0xB000 := l.deep.resolve_right fun z => s0 z.1
    refine ⟨?_, fun k => u16_absurd ((H2 _ k.2).2.2.2 b way) low⟩
    by_cases d : c.air.w < 0x8000
    · have e : b = airMove c.air true := by simpa [airWays, d] using way
      rcases u16_split b.p 0xB000 with k | k
      · exact .falls k (down_way way hi (slow d)).2 s0 d cp e
      · exact .floor k
    · rcases inv.2 with k | ⟨t, is, _⟩
      · exact (u16_absurd (u16_le_lt (up_way way hi d) k) low).elim
      · cases t with
        | floor => exact absurd is.1 s0
        | falls => exact absurd is.2.2.2 d
        | f1 =>
          have w := way; rw [is.2] at w
          have u := H2 b w
          exact .second u.2.1 u.2.2.1 w
        | s1 =>
          have u := (H3 _ is.2).2 b way
          exact .rises u.2.1 u.2.2.1 u.1
        | f2 => exact (u16_absurd ((H2 _ is.2).2.2.2 b way) low).elim
        | s2 =>
          obtain ⟨a, ha, h2⟩ := is.2
          exact (u16_absurd (((H3 a ha).2 _ h2).2.2.2 b way) low).elim

/-! ## One frame -/

/-- Before a frame that leaves him at `$A5` or lower down: he is short of the block, or behind its edge and not on his way to the right. -/
theorem Front.source {c : Foot} (h : Front c) (l : Level c) (hi : c.p < 809472) {y : X} {m : Int} {b : AirS} (inv : Round.Inv c) (mv : Round.Treads c y m b) (low : 0xA500 ≤ b.p) :
    c.p < 807936 ∨ (0xA500 ≤ c.air.p ∧ Back c.x.v ∧ c.p < 808896 ∧ (c.air.w < 0x8000 → c.air.p < 0xB000 → ∃ n, n ≤ 2 ∧ quick n c.air ∧ c.p + 288 * n < 808896)) := by
  by_cases s : c.p < 807936
  · exact .inl s
  rcases u16_split c.air.p 0xA500 with k | k
  · have := (l.moved mv.moved).1 k low
    unfold beside at this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega
  refine .inr ⟨k, ?_⟩
  cases h (by omega) k with
  | falls w p bk n few soon place => exact ⟨bk, by omega, fun _ _ => ⟨n, few, soon, place⟩⟩
  | stands p bk place => exact ⟨bk, place, fun _ q => (u16_absurd q p).elim⟩
  | rises w bk place => exact ⟨bk, place, fun q _ => (u16_absurd q w).elim⟩
  | second st a _ => exact absurd ⟨st, a⟩ (treads_height inv l mv low).2

theorem quick_next {n : Nat} {a : AirS} (h : quick n a) (up : (airMove a true).p < 0xB000) : ∃ k, n = k + 1 ∧ quick k (airMove a true) := by
  cases n with
  | zero => exact (u16_absurd up h).elim
  | succ k => exact ⟨k, rfl, h.resolve_left fun q => u16_absurd up q⟩

/-- **A frame in front of the base block.** Behind it he is not past pixel 3160 at `$A5` or lower down, and if he goes on, he is as `Low` says. -/
theorem Front.next {c c' : Foot} (h : Front c) (inv : Round.Inv c) (l : Level c) (br : Brisk c) (hi : c.p < 809472) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b)
    (ld : Lands y m b c') (lo : 802816 ≤ m) (low : 0xA500 ≤ b.p) :
    Front c' ∧ m < 808960 ∧ c'.p < 809216 := by
  obtain ⟨em, s40, s2⟩ := treads_speed inv.1 mv
  have src := h.source l hi inv mv low
  have mb : m < 808960 := by
    rcases src with s | ⟨_, bk, s, _⟩
    · omega
    · have := bk.sv; omega
  obtain ⟨pos, neg⟩ := ld.left low lo mb
  have grab (a : 808448 ≤ m) (p : b.p < 0xA800) (w : 0x8000 ≤ b.w) : False :=
    inv.no_grab mv (l.moved mv.moved).1 ⟨⟨low, p⟩, w, by omega⟩
  have far : c'.p < 809216 := by
    by_cases q : 0 < sv y.v
    · rcases pos q with k | k <;> omega
    · rcases (neg (by omega)).2 with k | k <;> omega
  refine ⟨fun c5 p5 => ?_, mb, far⟩
  -- behind pixel 3156 he has been stopped, unless he rises at `$A5` to `$A7`
  have key : (¬ (0x8000 ≤ b.w ∧ b.p < 0xA800)) → Back c'.x.v ∧ (c'.p < 808896 ∨ b.w < 0x8000 ∧ b.p < 0xB000) := by
    intro no
    by_cases q : 0 < sv y.v
    · rcases pos q with ⟨e, _, k | k | k⟩ | ⟨e, v⟩
      · omega
      · omega
      · exact absurd k no
      · exact ⟨.inl v, .inl (by omega)⟩
    · obtain ⟨bk, k⟩ := neg (by omega)
      refine ⟨bk, ?_⟩
      rcases k with k | k
      · left
        rcases src with s | ⟨_, bk, s, _⟩ <;> omega
      · exact .inr ⟨k.1, k.2.1⟩
  have rising (w : 0x8000 ≤ b.w) (p : b.p < 0xB000) : c'.st ≠ 0 ∧ c'.air = b := by
    have k := ld.head low p w (by omega) (by omega)
    have r : risesOn (m / 256) true = true := by unfold risesOn; simp; omega
    rw [ite_eq_left r] at k
    exact ⟨(ld.rises low p w).1, k⟩
  cases (treads_height inv l mv low).1 with
  | floor p =>
    obtain ⟨bk, k⟩ := key fun k => u16_absurd (u16_b0 k.2) p
    exact .stands (ld.floor p).2.1 bk (k.resolve_right fun k => u16_absurd k.2 p)
  | rises p w a =>
    obtain ⟨bk, k⟩ := key fun k => u16_absurd k.2 a
    exact .rises (by rw [(rising w p).2]; exact w) bk (k.resolve_right fun k => u16_absurd k.1 w)
  | second p w a =>
    obtain ⟨st, e⟩ := rising w (u16_b0 p)
    refine .second st (by rw [e]; exact a) ?_
    have m8 : m < 808448 := Int.not_le.1 fun q => grab q p w
    by_cases q : 0 < sv y.v
    · rcases pos q with k | k <;> omega
    · rcases (neg (by omega)).2 with k | k
      · omega
      · exact (u16_absurd k.1 w).elim
  | falls p w st cw cp e =>
    obtain ⟨_, ea⟩ := ld.sinks low p w
    obtain ⟨bk, _⟩ := key fun k => u16_absurd w k.1
    rcases src with s | ⟨_, bk0, s, q⟩
    · -- from beside the block
      have : ∃ n, quick (n + 1) c.air ∧ (n ≤ 2 ∨ n = 3 ∧ sv c.x.v ≤ 10) := by
        rcases u16_split c.air.p 0xA500 with k | k
        · exact br.enters s st cw k (by rw [← e]; exact low)
        · obtain ⟨n, qn, o⟩ := br.inside s st cw k cp
          obtain ⟨j, rfl, _⟩ := quick_next qn (by rw [← e]; exact p)
          exact ⟨j, qn, .inl (by omega)⟩
      obtain ⟨n, qn, o⟩ := this
      obtain ⟨j, hj, qj⟩ := quick_next qn (by rw [← e]; exact p)
      obtain rfl : j = n := by omega
      rw [← e, ← ea] at qj
      by_cases v : 0 < sv y.v
      · rcases o with o | ⟨rfl, o⟩
        · refine .falls (by rw [ea]; exact w) (by rw [ea]; exact p) bk j o qj ?_
          rcases pos v with ⟨a, _, k | k | k⟩ | k
          · omega
          · omega
          · exact (u16_absurd w k.1).elim
          · omega
        · exfalso
          rcases pos v with ⟨a, _, k | k | k⟩ | k
          · omega
          · omega
          · exact u16_absurd w k.1
          · omega
      · rcases (neg (by omega)).2 with k | k <;> omega
    · -- in the block already
      obtain ⟨n, few, qn, pl⟩ := q cw cp
      obtain ⟨j, rfl, qj⟩ := quick_next qn (by rw [← e]; exact p)
      rw [← e, ← ea] at qj
      have := bk0.sv
      refine .falls (by rw [ea]; exact w) (by rw [ea]; exact p) bk j (by omega) qj ?_
      by_cases v : 0 < sv y.v
      · rcases pos v with k | k <;> omega
      · rcases (neg (by omega)).2 with k | k <;> omega

/-- Behind any movement from there he is short of pixel 3162. -/
theorem Front.reach {c : Foot} (h : Front c) (low : 0xA500 ≤ c.air.p) (ok : Round.Sane c.x) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b) : m < 809472 := by
  obtain ⟨em, s40, s2⟩ := treads_speed ok mv
  by_cases s : c.p < 807936
  · omega
  cases h (by omega) low with
  | falls w p bk n few soon place => have := bk.sv; omega
  | stands p bk place => have := bk.sv; omega
  | rises w bk place => have := bk.sv; omega
  | second st a place => omega

theorem little {p w : UInt16} (h : p < 0x800) (s : (p &&& 0xFFF) + w < 0x1500) (d : w < 0x8000) : p + w < 0x1500 := by bv_decide

/-- From `$CE` < 8 a movement takes him to less than `$15`. -/
theorem fall_little {c : Foot} (l : Level c) (h : c.air.p < 0x800) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b) : b.p < 0x1500 := by
  have up {q : UInt16} (k : q ≤ c.air.p) : q < 0x1500 := by revert k h; generalize c.air.p = v; bv_decide
  cases mv with
  | ground _ _ _ => exact up (by bv_decide)
  | jump _ _ s0 _ p5 _ =>
    have := (leap_nat c.x.xa.toNat c.x.xa.toNat_lt).2
    rw [show c.x.xa.toNat.toUInt8 = c.x.xa from UInt8.ofNat_toNat] at this
    show (c.air.p &&& 0xFF00) + (leap 0xB000 c.x.xa).w < 0x1500
    revert this p5 h; generalize c.air.p = v; generalize (leap 0xB000 c.x.xa).w = u
    intro h p5 k; rcases k with rfl | rfl <;> bv_decide
  | flight _ _ s0 _ hi _ _ way =>
    by_cases d : c.air.w < 0x8000
    · rw [way_p way]; exact little h (l.fair.short d) d
    · exact up (up_way way hi d)

#print axioms Front.next
end Smb.Level.Surface.FrontOf

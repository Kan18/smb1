import Smb.Level.Surface.SkyClimb

/-!
# The arcs from the last stair, from a stomp, and from anywhere at pixel 2870: numbers only

`Start`: a height, a speed upwards, and the least gravity on the way up and on the way down. `Start.at m` is the arc `m` frames later: the highest that he can be, if he is not higher at the start and
his gravities are not smaller. `Above s m r`: he is not higher than that, and not faster upwards. One frame in the air keeps it (`Above.flight`), and more speed downwards or less height does no harm.

`Calm r`: he will not get above `$CE` = 8 before he takes off again, wherever he is.

`Arch n r`, `n` the number of frames since the goombas were loaded: `Calm`, or `m` frames behind one of the four starts of `Kind`, with the place that he can have then. `Arch.low`: from pixel 3158 on, and
with `n` at most 401, he is on the screen with `$CE` at 8 or more.

The level's numbers are in `Kind.start` and `Kind.reach` only: the last stair's height (`$30`) and the last place on it (pixel 3038), the goombas' last place, and the pole's column in `Arch.low`.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon

/-- A speed as a number, in 1/256 pixel a frame. -/
def signed (w : UInt16) : Int := if w < 0x8000 then w.toNat else (w.toNat : Int) - 65536
/-- His height, in 1/256 pixel from the top of the screen downwards. -/
def drop (r : Ram) : Int := (tall r).toNat - 0x810000
/-- His speed downwards. -/
def fast (r : Ram) : Int := signed (cat (r 0x9F) (r 0x433))

structure Start where
  t : Int
  w : Int
  g : Int
  d : Int

/-- One frame. -/
def Start.go (s : Start) (x : Int × Int) : Int × Int := (x.1 + x.2, min 1024 (x.2 + if x.2 < 0 then s.g else s.d))
def Start.at (s : Start) : Nat → Int × Int
  | 0 => (s.t, s.w)
  | m + 1 => s.go (s.at m)

/-- **He is not above the arc `s`, `m` frames behind its start.** -/
structure Above (s : Start) (m : Nat) (r : Ram) : Prop where
  t : (s.at m).1 ≤ drop r
  w : (s.at m).2 ≤ fast r
  g : fast r < 0 → s.g ≤ (r 0x709).toNat
  d : s.d ≤ (r 0x70A).toNat

/-- **He will not get above `$CE` = 8**, falling with 30 or more. -/
def Calm (r : Ram) : Prop := 2048 ≤ drop r ∧ (fast r < 0 → (30 - fast r) * (30 - fast r) ≤ 60 * (drop r - 2048))

/-- **One frame in the air**: `s` before it, `q` behind it. -/
structure Flight (s q : Ram) : Prop where
  t : drop q = drop s + fast s
  w : min 1024 (fast s + (q 0x709).toNat) ≤ fast q
  d : q 0x70A = s 0x70A
  g : q 0x709 = s 0x709 ∧ fast s < 0 ∨ q 0x709 = s 0x70A

variable {s q r : Ram} {a : Start} {m n : Nat}

theorem Above.flight (h : Above a m s) (f : Flight s q) (g0 : 0 ≤ a.g) (gd : a.g ≤ a.d) : Above a (m + 1) q := by
  obtain ⟨t, w, g, d⟩ := h
  obtain ⟨t', w', d', g'⟩ := f
  have k : (a.at (m + 1)) = ((a.at m).1 + (a.at m).2, min 1024 ((a.at m).2 + if (a.at m).2 < 0 then a.g else a.d)) := rfl
  have gq : a.g ≤ (q 0x709).toNat ∧ (0 ≤ fast s → a.d ≤ (q 0x709).toNat) := by
    rcases g' with ⟨e, u⟩ | e
    · rw [e]; exact ⟨g u, fun k => by omega⟩
    · rw [e]; exact ⟨by omega, fun _ => d⟩
  refine ⟨by rw [k]; show _ + _ ≤ _; omega, ?_, fun _ => gq.1, by rw [d']; exact d⟩
  rw [k]; show min 1024 _ ≤ _
  split <;> omega

theorem sq_mono {a b : Int} (h0 : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := Int.mul_le_mul h h h0 (by omega)

theorem Calm.flight (h : Calm s) (f : Flight s q) (g : fast s < 0 → 30 ≤ (s 0x709).toNat) (d : 30 ≤ (s 0x70A).toNat) : Calm q := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨t', w', _, g'⟩ := f
  have gq : 30 ≤ (q 0x709).toNat := by
    rcases g' with ⟨e, u⟩ | e
    · rw [e]; exact g u
    · rw [e]; exact d
  by_cases u : fast s < 0
  · have k := h2 u
    have e : (30 - fast s) * (30 - fast s) = fast s * fast s - 60 * fast s + 900 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have pos : 0 ≤ fast s * fast s := by have := sq_mono (Int.le_refl 0) (show 0 ≤ - fast s by omega); rwa [Int.neg_mul_neg] at this
    refine ⟨by omega, fun v => ?_⟩
    have := sq_mono (a := 30 - fast q) (b := - fast s) (by omega) (by omega)
    rw [Int.neg_mul_neg] at this
    omega
  · exact ⟨by omega, fun v => by omega⟩

/-- High enough up for the speed `V` he is `Calm`. -/
theorem Calm.of (V : Int) (v : -V ≤ fast r) (h : 2048 ≤ drop r) (room : (30 + V) * (30 + V) ≤ 60 * (drop r - 2048)) : Calm r :=
  ⟨h, fun u => Int.le_trans (sq_mono (by omega) (by omega)) room⟩

theorem Calm.congr (h : Calm s) (t : drop q = drop s) (w : fast q = fast s) : Calm q := by unfold Calm; rw [t, w]; exact h

/-! ## The four starts -/

inductive Kind | quick | slow | any | stomp

/-- In 1/256 pixels. `quick`, `slow`: a jump off the last stair, `$CE` = `$30`. `any`: the highest that he can be anywhere. `stomp`: with his head at the top of the screen. -/
def Kind.start : Kind → Start
  | .quick => ⟨0x3000, -1280, 0x28, 0x90⟩
  | .slow => ⟨0x3000, -1024, 0x1E, 0x60⟩
  | .any => ⟨-0x7300, -1280, 0x1E, 0x28⟩
  | .stomp => ⟨-0x2000, -1024, 0x1E, 0x28⟩

/-- He is short of this place `m` frames behind the start, `n` the number of the goombas' movements by then. -/
def Kind.reach (n m : Nat) : Kind → Int
  | .quick | .slow => 3038 * 256 + 640 * m
  | .any => 2870 * 256 + 640 + 640 * m
  | .stomp => 2807 * 256 + 128 * (n - 1 - m) + 640 * m

/-- **Where he can be, `n` movements of the goombas after their start.** -/
def Arch (n : Nat) (r : Ram) : Prop := Calm r ∨ ∃ (k : Kind) (m : Nat), Above k.start m r ∧ placeR r < k.reach n m

theorem Kind.pulls (k : Kind) : 0 ≤ k.start.g ∧ k.start.g ≤ k.start.d := by cases k <;> decide

theorem Above.congr (h : Above a m s) (t : drop q = drop s) (w : fast s ≤ fast q) (g : q 0x709 = s 0x709) (d : q 0x70A = s 0x70A) : Above a m q :=
  ⟨by rw [t]; exact h.t, by have := h.w; omega, fun u => by rw [g]; exact h.g (by omega), by rw [d]; exact h.d⟩

/-- **One frame in the air.** `r` is where he is behind the frame. -/
theorem Arch.flight (h : Arch n s) (f : Flight s q) (g : fast s < 0 → 30 ≤ (s 0x709).toNat) (d : 30 ≤ (s 0x70A).toNat) (p : placeR r ≤ placeR s + 640) :
    Calm q ∨ ∃ (k : Kind) (m : Nat), Above k.start m q ∧ placeR r < k.reach (n + 1) m := by
  rcases h with h | ⟨k, m, h, l⟩
  · exact .inl (h.flight f g d)
  · refine .inr ⟨k, m + 1, h.flight f k.pulls.1 k.pulls.2, ?_⟩
    cases k <;> simp only [Kind.reach] at l ⊢ <;> omega

/-! ## By the pole -/

/-- On his way down he only gets lower. -/
theorem Start.later (a : Start) (d0 : 0 ≤ a.d) {M : Nat} (t : 2048 ≤ (a.at M).1) (w : 0 ≤ (a.at M).2) : ∀ m, M ≤ m → 2048 ≤ (a.at m).1 ∧ 0 ≤ (a.at m).2 := by
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.le.dest hm
  clear hm
  induction j with
  | zero => exact ⟨t, w⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨?_, ?_⟩
    · show 2048 ≤ (a.at (M + j)).1 + (a.at (M + j)).2; omega
    · show 0 ≤ min 1024 ((a.at (M + j)).2 + if (a.at (M + j)).2 < 0 then a.g else a.d)
      split <;> omega

def Kind.back : Kind → Nat
  | .quick | .slow => 49
  | .any => 115
  | .stomp => 76

theorem Kind.back_low (k : Kind) : 2048 ≤ (k.start.at k.back).1 ∧ 0 ≤ (k.start.at k.back).2 := by cases k <;> native_decide

/-- **At pixel 3158 he is below the pole's top.** -/
theorem Arch.drop (h : Arch n r) (hn : n ≤ 401) (p : 808448 ≤ placeR r) : 2048 ≤ drop r := by
  rcases h with h | ⟨k, m, h, l⟩
  · exact h.1
  · have b : k.back ≤ m := by cases k <;> simp only [Kind.reach, Kind.back] at l ⊢ <;> omega
    exact Int.le_trans (k.start.later (Int.le_trans k.pulls.1 k.pulls.2) k.back_low.1 k.back_low.2 m b).1 h.t

/-- As cells: he is on the screen, with `$CE` at 8 or more. -/
theorem drop_cells (page : r 0xB5 ≤ 1) (h : 2048 ≤ drop r) : r 0xB5 = 1 ∧ 8 ≤ r 0xCE := by
  have t : 0x810800 ≤ tall r := UInt32.le_iff_toNat_le.2 (by unfold drop at h; show 0x810800 ≤ _; omega)
  unfold tall high24 at t
  generalize r 0xB5 = a at *; generalize r 0xCE = b at *; generalize r 0x416 = c at *
  constructor <;> bv_decide

theorem Arch.low (h : Arch n r) (hn : n ≤ 401) (page : r 0xB5 ≤ 1) (p : 808448 ≤ placeR r) : r 0xB5 = 1 ∧ 8 ≤ r 0xCE := drop_cells page (h.drop hn p)

#print axioms Arch.flight
#print axioms Arch.low
end Smb.Level.Surface.Arcs

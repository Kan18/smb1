import Smb.Level.Play.Castle

/-!
# From holding the flagpole to the castle, the slide included

`$0E` is 4 while he slides and 5 behind it. At `$A2` or lower (`$CE` at least `$A2`) `FlagpoleRoutine` sets `$0E` to 5 in the frame of the grab, so
there is no frame with `$0E` = 4 (`low`). Anywhere higher `$0E` stays 4 until the flag `$D4` is at `$AA`, and it goes down by at most 2 a frame.
While `$0E` = 4 no direction is held for him, so his routine sets `$789` to 0, and the first wait on the pole (24 frames) is not made up later.
What the slide itself takes, 35 frames or more from a flag at `$64` or higher up, is more than that wait and the 12 frames by which `castle_113` is worse
than `castle_125`.

**`held_left`**: behind the frame of the grab he is short of pixel 3267 for 125 frames, from any height, if after a low grab `$45` is 2 or the fraction
`$400` is below 48. `held_early`, for 124 frames, asks for neither.

Only for a flag that is still there: with another object in the sixth slot `FlagpoleSlide` sets `$0E` to 5 after one frame, from any height.
-/
namespace Smb.Level.Surface.Home
open Smb.Level.Play Smb.Exec.Launch

/-- A state between two frames, behind the grab. -/
structure Glider where
  c : Stroller
  /-- `$0E` = 4. -/
  slide : Bool
  /-- `$D4`, the height of the flag in the sixth slot. -/
  flag : UInt8
  /-- `$0E` has become 5 in the frame of the grab. -/
  low : Bool

/-- One frame of the slide or of the walk. -/
inductive Glide (push : Bool) : Glider → Glider → Prop
  | paused (g) : Glide push g g
  /-- The flag goes down. `$789` is free. -/
  | slides {g : Glider} {side run flag : UInt8} : g.slide = true → run = (if g.c.run = 0 then 0 else g.c.run - 1) → flag.toNat ≤ g.flag.toNat + 2 →
      Glide push g { g with c := { g.c with side, run }, flag }
  /-- The flag is down. -/
  | ends {g : Glider} {side run flag : UInt8} : g.slide = true → run = (if g.c.run = 0 then 0 else g.c.run - 1) → 0xAA ≤ g.flag →
      Glide push g { c := { g.c with side, run }, slide := false, flag, low := false }
  | walks {g : Glider} {c : Stroller} {flag : UInt8} : g.slide = false → Stroll push (if g.low then 3 else 0) g.c c → Glide push g { g with c, flag }

/-- Behind the frame of the grab. `mds` and `q`: what `$45` may be behind a low grab, and the last place of a grab, in 1/256 pixel. -/
structure Holding (mds : List UInt8) (q : Nat) (g : Glider) : Prop where
  st : g.c.st = 3
  still : g.c.x.v = 0 ∧ g.c.x.f = 0
  face : g.c.x.face = 1
  md : g.c.x.md ∈ [0, 1, 2]
  run : g.c.run ≤ 0x18
  place : g.c.p < 3162 * 256
  way : (g.slide = true ∧ g.flag ≤ 0x64) ∨ (g.slide = false ∧ g.low = true ∧ g.c.side = 0x18 ∧ g.c.x.md ∈ mds ∧ g.c.p ≤ q)

/-- The walk behind a slide, as many frames in as `Castle` counts; its first wait may be over at once. -/
def Late (push : Bool) (q j : Nat) (c : Stroller) : Prop :=
  Castle push 0 [0, 1, 2] 65 q j c ∨
    (c.st = 3 ∧ c.x.v = 0 ∧ c.x.f = 0 ∧ c.x.md ∈ [0, 1, 2] ∧ c.side = 0 ∧ c.run = 0 ∧ c.x.face = 1 ∧ 24 ≤ j ∧ c.p ≤ q)

theorem tick_run (r : UInt8) : (if r = 0 then 0 else r - 1 : UInt8).toNat = r.toNat - 1 := by
  split
  · rename_i h; rw [h]; rfl
  · rename_i h
    have : 1 ≤ r := by revert h; bv_decide
    rw [UInt8.toNat_sub_of_le _ _ this]; rfl

theorem zero_nat {r : UInt8} (h : r.toNat = 0) : r = 0 := UInt8.toNat_inj.1 h

section
variable {push : Bool} (any : castleOk push 0 [0, 1, 2] castleGoal 65 = true)
include any

theorem Late.move {q j : Nat} (hj : j < 48 + 65) {c c' : Stroller} (h : Late push q j c) (s : Stroll push 0 c c') : Late push q (j + 1) c' := by
  rcases h with h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact .inl (h.move any hj s)
  cases s with
  | paused => exact .inr ⟨h1, h2, h3, h4, h5, h6, h7, by omega, h9⟩
  | hangs _ t s0 =>
    rcases t with ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd (e.trans h5) s0
    · rw [ite_eq_left h5] at e; exact absurd e s0
  | @over side run _ f t s0 =>
    have r0 : run = (0 : UInt8) := by
      rcases t with ⟨_, e⟩ | ⟨_, e⟩
      · exact e.trans h6
      · rw [ite_eq_left h6] at e; exact e
    exact .inl (.inl ⟨h1, h2, h3, h4, (by decide : (0x18 : UInt8) ≠ 0), .inr ⟨rfl, r0, by
      have : (0x18 : UInt8).toNat = 24 := rfl
      simp only; omega, by simp only; omega⟩⟩)
  | off _ f => rw [f] at h7; exact absurd h7 (by decide)
  | walks s1 => exact absurd h1 s1

/-- `i` frames behind the frame of the grab. -/
def Way (push : Bool) (mds : List UInt8) (goal q i : Nat) (g : Glider) : Prop :=
  (g.slide = true ∧ g.c.st = 3 ∧ g.c.x.v = 0 ∧ g.c.x.f = 0 ∧ g.c.x.md ∈ [0, 1, 2] ∧ g.c.x.face = 1 ∧ g.c.p < 3162 * 256 ∧
      ∃ t, t ≤ i ∧ g.flag.toNat ≤ 100 + 2 * t ∧ g.c.run.toNat + t ≤ 24 + (t - 24)) ∨
    (g.slide = false ∧ g.low = true ∧ castleOk push 3 mds goal 77 = true ∧ Castle push 3 mds 77 q i g.c) ∨
    (g.slide = false ∧ g.low = false ∧ ∃ j, j + 12 ≤ i ∧ Late push (3162 * 256 - 1) j g.c)

theorem Way.move {mds : List UInt8} {goal q i : Nat} (hi : i < 125) {g g' : Glider} (h : Way push mds goal q i g) (s : Glide push g g') :
    Way push mds goal q (i + 1) g' := by
  cases s with
  | paused =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, t, a, b, d⟩ | ⟨h1, h2, v, h⟩ | ⟨h1, h2, j, a, h⟩
    · exact .inl ⟨h1, h2, h3, h4, h5, h6, h7, t, by omega, b, d⟩
    · exact .inr (.inl ⟨h1, h2, v, h.move v (by omega) (.paused _)⟩)
    · exact .inr (.inr ⟨h1, h2, j, by omega, h⟩)
  | slides s1 r f =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, t, a, b, d⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · refine .inl ⟨h1, h2, h3, h4, h5, h6, h7, t + 1, by omega, by simp only; omega, ?_⟩
      simp only [r, tick_run]; omega
    · rw [h1] at s1; cases s1
    · rw [h1] at s1; cases s1
  | @ends side run flag s1 r f =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, t, a, b, d⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · have f := UInt8.le_iff_toNat_le.1 f
      rw [show (0xAA : UInt8).toNat = 170 from rfl] at f
      have r0 := zero_nat (r := if g.c.run = 0 then 0 else g.c.run - 1) (by rw [tick_run]; omega)
      rw [← r] at r0
      refine .inr (.inr ⟨rfl, rfl, i + 1 - 12, by omega, ?_⟩)
      by_cases z : side = 0
      · exact .inr ⟨h2, h3, h4, h5, z, r0, h6, by omega, by simp only; omega⟩
      · exact .inl (.inl ⟨h2, h3, h4, h5, z, .inl ⟨h6, by simp only [r0]; exact UInt8.zero_le, by omega, by simp only; omega⟩⟩)
    · rw [h1] at s1; cases s1
    · rw [h1] at s1; cases s1
  | walks s1 s =>
    rcases h with ⟨h1, _⟩ | ⟨h1, h2, v, h⟩ | ⟨h1, h2, j, a, h⟩
    · rw [h1] at s1; cases s1
    · rw [h2] at s; exact .inr (.inl ⟨h1, h2, v, h.move v (by omega) s⟩)
    · rw [h2] at s; exact .inr (.inr ⟨h1, h2, j + 1, by omega, h.move any (by omega) s⟩)

/-- **From the grab, slide and walk.** -/
theorem holding_short {mds : List UInt8} {goal q : Nat} (v : castleOk push 3 mds goal 77 = true) (room : q + 18 * 256 + goal < 3267 * 256)
    {w : Nat → Glider} (h : Holding mds q (w 0)) {n : Nat} (hn : n ≤ 125) (s : ∀ i, i < n → Glide push (w i) (w (i + 1))) :
    (w n).c.p < 3267 * 256 := by
  have all : ∀ i, i ≤ n → Way push mds goal q i (w i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have run := UInt8.le_iff_toNat_le.1 h.run
      rw [show (0x18 : UInt8).toNat = 24 from rfl] at run
      rcases h.way with ⟨a, b⟩ | ⟨a, b, d, e, f⟩
      · have b := UInt8.le_iff_toNat_le.1 b
        rw [show (0x64 : UInt8).toNat = 100 from rfl] at b
        exact .inl ⟨a, h.st, h.still.1, h.still.2, h.md, h.face, h.place, 0, by omega, by omega, by omega⟩
      · refine .inr (.inl ⟨a, b, v, .inl ⟨h.st, h.still.1, h.still.2, e, by rw [d]; decide, .inl ⟨h.face, by rw [d]; exact h.run, ?_, f⟩⟩⟩)
        rw [d]; decide
    | succ i ih => exact fun k => (ih (by omega)).move any (by omega) (s i (by omega))
  rcases all n (Nat.le_refl _) with ⟨_, _, _, _, _, _, p, _⟩ | ⟨_, _, _, k⟩ | ⟨_, _, j, a, k | k⟩
  · omega
  · have := k.near v (by omega); omega
  · have := k.near any (by omega); simp only [castleGoal] at this; omega
  · omega
end

/-! ## The numbers -/

theorem any_still : castleOk false 0 [0, 1, 2] castleGoal 65 = true := by native_decide
/-- With `$45` = 0 or 1 at the grab he gains up to 208/256 pixel more. -/
theorem right_still : castleOk false 3 [0, 1, 2] 22480 77 = true := by native_decide
/-- And no less than that. -/
theorem right_sharp : (castleOk false 3 [1] 22479 77 || castleOk false 3 [0] 22479 77) = false := by native_decide

/-- **125 frames behind the frame of the grab he is short of pixel 3267**, from any height, if `$45` = 2 after a low grab. -/
theorem held_left {w : Nat → Glider} (h : Holding [2] (3162 * 256 - 1) (w 0)) {n : Nat} (hn : n ≤ 125)
    (s : ∀ i, i < n → Glide false (w i) (w (i + 1))) : (w n).c.p < 3267 * 256 :=
  holding_short any_still castle_left (by decide) h hn s

/-- The same with any `$45`, if the fraction of his place at a low grab is below 48/256. -/
theorem held_early {w : Nat → Glider} (h : Holding [0, 1, 2] (3161 * 256 + 47) (w 0)) {n : Nat} (hn : n ≤ 125)
    (s : ∀ i, i < n → Glide false (w i) (w (i + 1))) : (w n).c.p < 3267 * 256 :=
  holding_short any_still right_still (by decide) h hn s

#print axioms held_left
#print axioms held_early
end Smb.Level.Surface.Home

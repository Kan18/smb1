import Smb.Level.Play.LaunchStep
import Smb.Exec.CastleOk

/-!
# From the flagpole to the castle, from Mario's own cells

`Stroll` is one frame with `$0E = 5` (`PlayerEndLevel`) as his cells see it, as long as bit 0 of `$490` is set at the end of every frame,
that is as long as the star flag's task `$746` is not counted up. Speed is not what makes this walk long: he first hangs on the pole
until `ClimbSideTimer` `$789` has run down twice (24 frames each), being moved by 14 and then by 4 pixels, and only then walks, from rest.

`castle_113`, `castle_124`, `castle_125`: from `$1D = 3`, `$789 = $18`, facing right, at rest, at pixel 3161 with any fraction, he is short of pixel 3267 after
113 frames whatever `$1D` is after the pole; after 124 if his first three movements behind the pole are on the ground; after 125
if moreover his moving direction `$45` is 2 at the start and nothing pushes him to the right.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X stepX stopped)

/-- What a frame of the walk sees: `$1D`, his speed cells, `$789`, `$783`, his position in 1/256 pixel, and how many of his next movements
are certainly on the ground. -/
structure Stroller where
  st : UInt8
  x : X
  side : UInt8
  run : UInt8
  p : Nat
  sure : Nat

/-- The two timers go down together, or stay. -/
def Ticked (c : Stroller) (side run : UInt8) : Prop :=
  (side = c.side ∧ run = c.run) ∨ (side = (if c.side = 0 then 0 else c.side - 1) ∧ run = (if c.run = 0 then 0 else c.run - 1))

/-- **One frame of the walk**, with Right held and bit 0 of `$490` set. `push`: a block on his left may push him by a pixel. `ground`: how
many movements behind the pole are certainly on the ground. That the pole still holds him 14 pixels further (`over`) and no longer after 4
more (`off`), and that he does not get on it again, are facts about the level. -/
inductive Stroll (push : Bool) (ground : Nat) : Stroller → Stroller → Prop
  | paused (c) : Stroll push ground c c
  | hangs {c side run} : c.st = 3 → Ticked c side run → side ≠ 0 → Stroll push ground c { c with side := side, run := run }
  | over {c side run} : c.st = 3 → c.x.face = 1 → Ticked c side run → side = 0 →
      Stroll push ground c { c with x := { c.x with face := 2 }, side := 0x18, run := run, p := c.p + 14 * 256 }
  | off {c side run st} : c.st = 3 → c.x.face = 2 → Ticked c side run → side = 0 → st ≠ 3 →
      Stroll push ground c ⟨st, c.x, 0x18, run, c.p + 4 * 256, ground⟩
  | walks {c c' : Stroller} {side : UInt8} {coll area : UInt8} {y : X} : c.st ≠ 3 → c'.st ≠ 3 → (c.sure ≠ 0 → c.st = 0) → c'.sure = c.sure - 1 →
      Ticked c side c'.run → area ≠ 0 → coll &&& 1 = 1 → y = stepX c.x c.st 1 area 0 c'.run 5 1 coll →
      (c'.x.v = y.v ∨ c'.x.v = 0) → c'.x = stopped y c'.x.v → c'.p ≤ c.p + gainL push y.v → Stroll push ground c c'

/-! ## A movement is one of the check's -/

/-- `$703` as the check keeps it. -/
def cutX (x : X) : X := { x with rs := if x.rs = 0 then 0 else 1 }

theorem cut_ofX (x : X) : cut (ofX x) = ofX (cutX x) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem auto_cls (x : X) (st coll area : UInt8) (hc : coll &&& 1 = 1) (ha : area ≠ 0) :
    cutX (stepX x st 1 area 0 0 5 1 coll) = cutX (stepX (cutX x) (if st = 0 then 0 else 1) 1 1 0 0 5 1 1) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  apply xext <;> simp only [cutX, stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] <;> bv_decide

theorem cut_stopped (y : X) (w : UInt8) : cutX (stopped y w) = stopped (cutX y) w := rfl

theorem auto_succ {push : Bool} {x x' y : X} {k : Nat} {st coll area : UInt8} (hk : k ≠ 0 → st = 0) (hc : coll &&& 1 = 1) (ha : area ≠ 0)
    (hy : y = stepX x st 1 area 0 0 5 1 coll) (hv : x'.v = y.v ∨ x'.v = 0) (hx : x' = stopped y x'.v) :
    ((cut (ofX x'), k - 1), gainL push y.v) ∈ castleSucc push (cut (ofX x), k) := by
  have e := auto_cls x st coll area hc ha
  rw [← hy] at e
  generalize hz : stepX (cutX x) (if st = 0 then 0 else 1) 1 1 0 0 5 1 1 = z at e
  have ev : z.v = y.v := (congrArg X.v e).symm
  unfold castleSucc
  refine List.mem_flatMap.2 ⟨if st = 0 then 0 else 1, ?_, ?_⟩
  · unfold airs
    by_cases k0 : k = 0
    · simp only [k0, ite_true]; split <;> simp
    · simp [k0, hk k0]
  · simp only [cut_ofX, stepL_eq, hz]
    refine List.mem_map.2 ⟨x'.v, ?_, ?_⟩
    · show x'.v ∈ stopsOf z.v
      rw [ev]
      unfold stopsOf
      split
      · rename_i h0; rcases hv with h | h <;> simp [h, h0]
      · rcases hv with h | h <;> simp [h]
    · have e3 : cut (stoppedL (ofX z) x'.v) = ofX (cutX x') := by
        rw [stoppedL_eq, cut_ofX, cut_stopped, ← e, ← cut_stopped, ← hx]
      have e4 : (ofX z).v = y.v := ev
      rw [e3, e4]

/-! ## What the check gives -/

theorem foldlC_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (L : List (α × Nat)) (m0 : Std.HashMap α Nat) {t : α} {r : Nat}
    (h : (L.foldl (fun m e => m.insert e.1 e.2) m0)[t]? = some r) : m0[t]? = some r ∨ (t, r) ∈ L := by
  induction L generalizing m0 with
  | nil => exact .inl h
  | cons a L ih =>
    rcases ih _ h with h1 | h1
    · rw [Std.HashMap.getElem?_insert] at h1
      split at h1
      · rename_i he
        obtain ⟨a1, a2⟩ := a
        obtain rfl : a1 = t := eq_of_beq he
        obtain rfl : a2 = r := Option.some.inj h1
        exact .inr List.mem_cons_self
      · exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

theorem castleMap_mem {l : CLayer} {t : LX × Nat} {r : Nat} (h : (castleMap l)[t]? = some r) : (t, r) ∈ l.toList := by
  unfold castleMap at h
  rw [← Array.foldl_toList] at h
  rcases foldlC_mem _ _ h with h | h
  · simp at h
  · exact h

/-- `n` movements after the pole he is in layer `n` with a gain that covers his position. -/
def Behind5 (push : Bool) (k : Nat) (mds : List UInt8) (K n : Nat) (from_ : Nat) (c : Stroller) : Prop :=
  ∃ g, ((cut (ofX c.x), c.sure), g) ∈ (castleLayers push k mds K)[n]!.toList ∧ c.p ≤ from_ + g

section
variable {push : Bool} {k goal K : Nat} {mds : List UInt8}

theorem castle_parts (v : castleOk push k mds goal K = true) :
    castleFrom k mds (castleLayers push k mds K)[0]! = true ∧
      (∀ i, i < K → castleStep push goal (castleLayers push k mds K)[i]! (castleLayers push k mds K)[i+1]! = true) ∧
      ∀ e ∈ (castleLayers push k mds K)[K]!.toList, e.2 ≤ goal := by
  unfold castleOk at v
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at v
  refine ⟨v.1.1, v.1.2, fun e he => ?_⟩
  have := v.2
  rw [← Array.all_toList, List.all_eq_true] at this
  simpa using this e he

theorem Behind5.start (v : castleOk push k mds goal K = true) {q : Nat} {c : Stroller} (h0 : c.x.v = 0) (h1 : c.x.f = 0) (h2 : c.x.face = 2)
    (h3 : c.x.md ∈ mds) (h4 : c.sure = k) (hp : c.p ≤ q) : Behind5 push k mds K 0 q c := by
  have s := (castle_parts v).1
  simp only [castleFrom, List.all_eq_true, List.mem_range] at s
  have s := s _ h3 c.x.xa.toNat c.x.xa.toNat_lt (if c.x.rs = 0 then 0 else 1) (by split <;> simp)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 s
  have m := castleMap_mem hr
  refine ⟨r, ?_, by omega⟩
  have e : cut (ofX c.x) = ⟨0, 0, 2, c.x.md, c.x.xa.toNat.toUInt8, if c.x.rs = 0 then 0 else 1⟩ := by
    have a : c.x.xa.toNat.toUInt8 = c.x.xa := UInt8.ofNat_toNat
    simp only [cut, ofX, h0, h1, h2, a]
  rw [e, h4]; exact m

theorem Behind5.step (v : castleOk push k mds goal K = true) {n q : Nat} (hn : n < K) {c c' : Stroller} (h : Behind5 push k mds K n q c)
    {d : Nat} (s : ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc push (cut (ofX c.x), c.sure)) (hp : c'.p ≤ c.p + d) :
    Behind5 push k mds K (n + 1) q c' := by
  obtain ⟨g, hg, le⟩ := h
  have l := (castle_parts v).2.1 n hn
  simp only [castleStep] at l
  rw [← Array.all_toList, List.all_eq_true] at l
  have l := l _ hg
  simp only [Bool.and_eq_true, List.all_eq_true] at l
  have l := l.2 _ s
  split at l
  · rename_i r hr
    have : g + d ≤ r := by simpa using l
    exact ⟨r, castleMap_mem hr, by omega⟩
  · cases l

theorem Behind5.gain (v : castleOk push k mds goal K = true) {n q : Nat} (hn : n ≤ K) {c : Stroller} (h : Behind5 push k mds K n q c) :
    c.p ≤ q + goal := by
  obtain ⟨g, hg, le⟩ := h
  have : g ≤ goal := by
    rcases Nat.lt_or_eq_of_le hn with lt | rfl
    · have l := (castle_parts v).2.1 n lt
      simp only [castleStep] at l
      rw [← Array.all_toList, List.all_eq_true] at l
      have l := l _ hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at l
      exact l.1
    · exact (castle_parts v).2.2 _ hg
  omega

/-! ## The invariant -/

/-- **`i` frames after `$0E` has become 5.** -/
def Castle (push : Bool) (k : Nat) (mds : List UInt8) (K q i : Nat) (c : Stroller) : Prop :=
  (c.st = 3 ∧ c.x.v = 0 ∧ c.x.f = 0 ∧ c.x.md ∈ mds ∧ c.side ≠ 0 ∧
    ((c.x.face = 1 ∧ c.run ≤ c.side ∧ 24 ≤ c.side.toNat + i ∧ c.p ≤ q) ∨
      (c.x.face = 2 ∧ c.run = 0 ∧ 48 ≤ c.side.toNat + i ∧ c.p ≤ q + 14 * 256))) ∨
  (c.st ≠ 3 ∧ c.run = 0 ∧ ∃ n, 48 + n ≤ i ∧ Behind5 push k mds K n (q + 18 * 256) c)

theorem timed_down {c : Stroller} {side run : UInt8} (t : Ticked c side run) (h : c.side ≠ 0) :
    c.side.toNat ≤ side.toNat + 1 ∧ (c.run = 0 → run = 0) ∧ (c.run ≤ c.side → run ≤ side) := by
  rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, id, id⟩
  · refine ⟨?_, fun h => by simp [h], fun le => ?_⟩
    · rw [ite_eq_right h]
      have : 1 ≤ c.side := by revert h; generalize c.side = s; intro h; bv_decide
      rw [UInt8.toNat_sub_of_le _ _ this]
      have : (1 : UInt8).toNat = 1 := rfl
      omega
    · generalize c.side = s at *; generalize c.run = r at *; bv_decide

theorem Castle.move (v : castleOk push k mds goal K = true) {q i : Nat} (hi : i < 48 + K) {c c' : Stroller} (h : Castle push k mds K q i c)
    (s : Stroll push k c c') : Castle push k mds K q (i + 1) c' := by
  cases s with
  | paused =>
    rcases h with ⟨h1, h2, h3, h4, h5, ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩⟩ | ⟨a, b, n, d, e⟩
    · exact .inl ⟨h1, h2, h3, h4, h5, .inl ⟨a, b, by omega, e⟩⟩
    · exact .inl ⟨h1, h2, h3, h4, h5, .inr ⟨a, b, by omega, e⟩⟩
    · exact .inr ⟨a, b, n, by omega, e⟩
  | hangs st t s0 =>
    rcases h with ⟨h1, h2, h3, h4, h5, h⟩ | h
    · obtain ⟨t1, t2, t3⟩ := timed_down t h5
      refine .inl ⟨h1, h2, h3, h4, s0, ?_⟩
      rcases h with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩
      · exact .inl ⟨a, t3 b, by simp only; omega, e⟩
      · exact .inr ⟨a, t2 b, by simp only; omega, e⟩
    · exact absurd st h.1
  | over st f t s0 =>
    rcases h with ⟨h1, h2, h3, h4, h5, h⟩ | h
    · obtain ⟨t1, t2, t3⟩ := timed_down t h5
      rcases h with ⟨a, b, d, e⟩ | ⟨a, _⟩
      · have r0 := t3 b
        subst s0
        refine .inl ⟨h1, h2, h3, h4, (by decide : (0x18 : UInt8) ≠ 0), .inr ⟨rfl, by simp only; bv_decide, ?_, by simp only; omega⟩⟩
        have : (0 : UInt8).toNat = 0 := rfl
        have : (0x18 : UInt8).toNat = 24 := rfl
        simp only
        omega
      · rw [f] at a; exact absurd a (by decide)
    · exact absurd st h.1
  | off st f t s0 s3 =>
    rcases h with ⟨h1, h2, h3, h4, h5, h⟩ | h
    · obtain ⟨t1, t2, t3⟩ := timed_down t h5
      rcases h with ⟨a, _⟩ | ⟨a, b, d, e⟩
      · rw [f] at a; exact absurd a (by decide)
      · subst s0
        have : (0 : UInt8).toNat = 0 := rfl
        exact .inr ⟨s3, t2 b, 0, by omega, Behind5.start v h2 h3 f h4 rfl (by simp only; omega)⟩
    · exact absurd st h.1
  | walks s1 s2 sure sure' t ha hc hy hv hx hp =>
    rcases h with h | ⟨_, r0, n, hn, b⟩
    · exact absurd h.1 s1
    · have r1 : c'.run = 0 := by
        rcases t with ⟨_, e⟩ | ⟨_, e⟩
        · rw [e]; exact r0
        · rw [e, r0]; rfl
      rw [r1] at hy
      have m := auto_succ (push := push) sure hc ha hy hv hx
      rw [← sure'] at m
      exact .inr ⟨s2, r1, n + 1, by omega, b.step v (by omega) m hp⟩

theorem Castle.near (v : castleOk push k mds goal K = true) {q i : Nat} (hi : i ≤ 48 + K) {c : Stroller} (h : Castle push k mds K q i c) :
    c.p ≤ q + 18 * 256 + goal := by
  rcases h with ⟨_, _, _, _, _, ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩⟩ | ⟨_, _, n, hn, b⟩
  · omega
  · omega
  · exact b.gain v (by omega)

end

/-- `$0E` has just become 5 behind a grab of the pole from the air: he hangs on it at rest, facing right, at pixel 3161 with any fraction,
and `$789` is fresh. -/
structure Grabbed (mds : List UInt8) (c : Stroller) : Prop where
  st : c.st = 3
  still : c.x.v = 0 ∧ c.x.f = 0
  face : c.x.face = 1
  md : c.x.md ∈ mds
  side : c.side = 0x18
  run : c.run ≤ 0x18
  place : c.p < 3162 * 256

/-- Frames of the walk, one after the other. -/
def Strolls (push : Bool) (ground n : Nat) (w : Nat → Stroller) : Prop := ∀ i, i < n → Stroll push ground (w i) (w (i + 1))

theorem castle_short {push : Bool} {k K : Nat} {mds : List UInt8} (v : castleOk push k mds castleGoal K = true) {w : Nat → Stroller}
    (g : Grabbed mds (w 0)) {n : Nat} (hn : n ≤ 48 + K) (s : Strolls push k n w) : (w n).p < 3267 * 256 := by
  have all : ∀ i, i ≤ n → Castle push k mds K (3162 * 256 - 1) i (w i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have p := g.place
      refine .inl ⟨g.st, g.still.1, g.still.2, g.md, by rw [g.side]; decide, .inl ⟨g.face, by rw [g.side]; exact g.run, ?_, by omega⟩⟩
      rw [g.side]; decide
    | succ i ih => exact fun h => (ih (by omega)).move v (by omega) (s i (by omega))
  have := (all n (Nat.le_refl _)).near v hn
  simp only [castleGoal] at this
  omega

/-- **Whatever `$1D` is behind the pole**: short of the door for 113 frames. -/
theorem castle_113 {w : Nat → Stroller} (g : Grabbed [0, 1, 2] (w 0)) {n : Nat} (hn : n ≤ 113) (s : Strolls true 0 n w) :
    (w n).p < 3267 * 256 := castle_short castle_any g hn s

/-- **If his first three movements behind the pole are on the ground**: 124 frames. -/
theorem castle_124 {w : Nat → Stroller} (g : Grabbed [0, 1, 2] (w 0)) {n : Nat} (hn : n ≤ 124) (s : Strolls true 3 n w) :
    (w n).p < 3267 * 256 := castle_short castle_ground g hn s

/-- **If also he came to the pole moving left, and nothing pushes him to the right**: 125 frames, as recorded. -/
theorem castle_125 {w : Nat → Stroller} (g : Grabbed [2] (w 0)) {n : Nat} (hn : n ≤ 125) (s : Strolls false 3 n w) :
    (w n).p < 3267 * 256 := castle_short castle_left g hn s

#print axioms castle_113
#print axioms castle_124
#print axioms castle_125
end Smb.Level.Play

import Smb.Level.Play.Castle
import Smb.Exec.CastleFrom

/-!
# From the flagpole to the castle, with given start states

`CastleBy S xs …` is `Castle` with a condition `S` on his speed cells in the place of the one on `$45`; it is kept while he hangs, and it puts him in `xs` when he comes off
(`CastleStarts`). Facing left on the pole he may also have `$783` left, as behind a grab from the right. `slow_near`: with `$45` = 1 and `$700` below `$1C` at the grab.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X stepX stopped)

/-- `n` movements behind the pole he is in layer `n` with a gain that covers his position. -/
def BehindFrom (push : Bool) (k : Nat) (xs : List LX) (K n from_ : Nat) (c : Stroller) : Prop :=
  ∃ g, ((cut (ofX c.x), c.sure), g) ∈ (layersFrom push k xs K)[n]!.toList ∧ c.p ≤ from_ + g

/-- At rest and facing left with `S`, he is one of `xs`; and `S` does not look at his face. -/
structure CastleStarts (S : X → Prop) (xs : List LX) : Prop where
  face : ∀ x, S x → S { x with face := 2 }
  mem : ∀ x, S x → x.v = 0 → x.f = 0 → x.face = 2 → cut (ofX x) ∈ xs

section
variable {push : Bool} {k goal K : Nat} {xs : List LX} {S : X → Prop}

theorem from_parts (v : castleOkFrom push k xs goal K = true) :
    (∀ x ∈ xs, ∃ r, ((x, k), r) ∈ (layersFrom push k xs K)[0]!.toList) ∧
      (∀ i, i < K → castleStep push goal (layersFrom push k xs K)[i]! (layersFrom push k xs K)[i+1]! = true) ∧
      ∀ e ∈ (layersFrom push k xs K)[K]!.toList, e.2 ≤ goal := by
  unfold castleOkFrom at v
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at v
  refine ⟨fun x hx => ?_, v.1.2, fun e he => ?_⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (v.1.1 x hx)
    exact ⟨r, castleMap_mem hr⟩
  · have := v.2
    rw [← Array.all_toList, List.all_eq_true] at this
    simpa using this e he

theorem BehindFrom.step (v : castleOkFrom push k xs goal K = true) {n q : Nat} (hn : n < K) {c c' : Stroller} (h : BehindFrom push k xs K n q c)
    {d : Nat} (s : ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc push (cut (ofX c.x), c.sure)) (hp : c'.p ≤ c.p + d) :
    BehindFrom push k xs K (n + 1) q c' := by
  obtain ⟨g, hg, le⟩ := h
  have l := (from_parts v).2.1 n hn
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

theorem BehindFrom.gain (v : castleOkFrom push k xs goal K = true) {n q : Nat} (hn : n ≤ K) {c : Stroller} (h : BehindFrom push k xs K n q c) :
    c.p ≤ q + goal := by
  obtain ⟨g, hg, le⟩ := h
  have : g ≤ goal := by
    rcases Nat.lt_or_eq_of_le hn with lt | rfl
    · have l := (from_parts v).2.1 n lt
      simp only [castleStep] at l
      rw [← Array.all_toList, List.all_eq_true] at l
      have l := l _ hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at l
      exact l.1
    · exact (from_parts v).2.2 _ hg
  omega

/-- **`i` frames after `$0E` has become 5.** -/
def CastleBy (push : Bool) (k : Nat) (S : X → Prop) (xs : List LX) (K q i : Nat) (c : Stroller) : Prop :=
  (c.st = 3 ∧ c.x.v = 0 ∧ c.x.f = 0 ∧ S c.x ∧ c.side ≠ 0 ∧
    ((c.x.face = 1 ∧ c.run ≤ c.side ∧ 24 ≤ c.side.toNat + i ∧ c.p ≤ q) ∨
      (c.x.face = 2 ∧ c.run ≤ c.side ∧ 48 ≤ c.side.toNat + i ∧ c.p ≤ q + 14 * 256))) ∨
  (c.st ≠ 3 ∧ c.run = 0 ∧ ∃ n, 48 + n ≤ i ∧ BehindFrom push k xs K n (q + 18 * 256) c)

/-- A movement of the check. -/
theorem CastleBy.walks (v : castleOkFrom push k xs goal K = true) {q i : Nat} (hi : i < 48 + K) {c c' : Stroller} (h : CastleBy push k S xs K q i c) (n3 : c.st ≠ 3)
    (n3' : c'.st ≠ 3) (run : c'.run = 0) {d : Nat} (m : ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc push (cut (ofX c.x), c.sure)) (hp : c'.p ≤ c.p + d) :
    CastleBy push k S xs K q (i + 1) c' := by
  rcases h with h | ⟨_, _, n, hn, b⟩
  · exact absurd h.1 n3
  · exact .inr ⟨n3', run, n + 1, by omega, b.step v (by omega) m hp⟩

theorem CastleBy.move (v : castleOkFrom push k xs goal K = true) (st0 : CastleStarts S xs) {q i : Nat} (hi : i < 48 + K) {c c' : Stroller}
    (h : CastleBy push k S xs K q i c) (s : Stroll push k c c') : CastleBy push k S xs K q (i + 1) c' := by
  have t0 : (0 : UInt8).toNat = 0 := rfl
  have t24 : (0x18 : UInt8).toNat = 24 := rfl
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
      · exact .inr ⟨a, t3 b, by simp only; omega, e⟩
    · exact absurd st h.1
  | over st f t s0 =>
    rcases h with ⟨h1, h2, h3, h4, h5, h⟩ | h
    · obtain ⟨t1, t2, t3⟩ := timed_down t h5
      rcases h with ⟨a, b, d, e⟩ | ⟨a, _⟩
      · have r0 := t3 b
        subst s0
        exact .inl ⟨h1, h2, h3, st0.face _ h4, (by decide : (0x18 : UInt8) ≠ 0), .inr ⟨rfl, by simp only; bv_decide, by simp only; omega, by simp only; omega⟩⟩
      · rw [f] at a; exact absurd a (by decide)
    · exact absurd st h.1
  | off st f t s0 s3 =>
    rcases h with ⟨h1, h2, h3, h4, h5, h⟩ | h
    · obtain ⟨t1, t2, t3⟩ := timed_down t h5
      rcases h with ⟨a, _⟩ | ⟨a, b, d, e⟩
      · rw [f] at a; exact absurd a (by decide)
      · have r0 := t3 b
        subst s0
        obtain ⟨r, hr⟩ := (from_parts v).1 _ (st0.mem _ h4 h2 h3 f)
        exact .inr ⟨s3, by simp only; bv_decide, 0, by omega, r, hr, by simp only; omega⟩
    · exact absurd st h.1
  | walks s1 s2 sure sure' t ha hc hy hv hx hp =>
    have r1 : c'.run = 0 := by
      rcases h with h | ⟨_, r0, _⟩
      · exact absurd h.1 s1
      · rcases t with ⟨_, e⟩ | ⟨_, e⟩
        · rw [e]; exact r0
        · rw [e, r0]; rfl
    rw [r1] at hy
    have m := auto_succ (push := push) sure hc ha hy hv hx
    rw [← sure'] at m
    exact h.walks v hi s1 s2 r1 m hp

theorem CastleBy.near (v : castleOkFrom push k xs goal K = true) {q i : Nat} (hi : i ≤ 48 + K) {c : Stroller} (h : CastleBy push k S xs K q i c) :
    c.p ≤ q + 18 * 256 + goal := by
  rcases h with ⟨_, _, _, _, _, ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩⟩ | ⟨_, _, n, hn, b⟩
  · omega
  · omega
  · exact b.gain v (by omega)
end

/-! ## `$45` = 1 and `$700` below `$1C` -/

def Slow (x : X) : Prop := x.md = 1 ∧ x.xa < 0x1C

theorem slow_starts : CastleStarts Slow slowStarts where
  face _ h := h
  mem x h h0 h1 h2 := by
    have lt : x.xa.toNat < 0x1C := UInt8.lt_iff_toNat_lt.1 h.2
    have a : x.xa.toNat.toUInt8 = x.xa := UInt8.ofNat_toNat
    refine List.mem_flatMap.2 ⟨x.xa.toNat, List.mem_range.2 lt, List.mem_map.2 ⟨if x.rs = 0 then 0 else 1, by split <;> simp, ?_⟩⟩
    simp only [cut, ofX, h0, h1, h2, h.1, a]

/-! ## Any `$700` -/

/-- `$45` is one of `mds`. -/
def Heads (mds : List UInt8) (x : X) : Prop := x.md ∈ mds

theorem heads_starts (mds : List UInt8) : CastleStarts (Heads mds) (anyStarts mds) where
  face _ h := h
  mem x h h0 h1 h2 := by
    have a : x.xa.toNat.toUInt8 = x.xa := UInt8.ofNat_toNat
    refine List.mem_flatMap.2 ⟨x.md, h, List.mem_flatMap.2 ⟨x.xa.toNat, List.mem_range.2 x.xa.toNat_lt, List.mem_map.2 ⟨if x.rs = 0 then 0 else 1, by split <;> simp, ?_⟩⟩⟩
    simp only [cut, ofX, h0, h1, h2, a]

#print axioms CastleBy.move
#print axioms slow_starts
end Smb.Level.Play

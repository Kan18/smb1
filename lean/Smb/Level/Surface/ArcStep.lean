import Smb.Level.Surface.ArcRise
import Smb.Level.Surface.ArcWent

/-!
# One step of the invariant, numbers only

`Arc n r`: what is carried from the exit pipe to the pole, `n` movements after the goombas were loaded. Left of pixel 2870 it is `High` and the gravity `$28`, nothing else. From there on also:

* if he stands, his `$CE` is at `$30` or more, and from pixel 3038 on at `$80` or more;
* `Arch n r`.

`settle`: his routine (`Rise`) and the rest of the frame (`Went`, `Skips`) keep it.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Skies Smb.Level.Surface.Steer

variable {n : Nat} {r s q e r' : Ram}

/-- He stands on the stairs or lower down; behind the stairs at `$80` or lower. -/
def Stood (r : Ram) : Prop := r 0x1D = 0 → 0x3000 ≤ drop r ∧ (777728 ≤ placeR r → 0x8000 ≤ drop r)

/-- **The invariant.** -/
structure Arc (n : Nat) (r : Ram) : Prop where
  high : High r
  pull : 0x28 ≤ (r 0x70A).toNat
  rest : 734720 ≤ placeR r → Stood r ∧ Arch n r

/-! ## Cells -/

theorem drop_same (h : ∀ i ∈ ([0xB5, 0xCE, 0x416] : List UInt16), q i = s i) : drop q = drop s := by unfold drop; rw [tall_congr h]
theorem fast_same (h : q 0x9F = s 0x9F) (k : q 0x433 = s 0x433) : fast q = fast s := by unfold fast; rw [h, k]

private theorem up {a b : Nat} (h : a ≤ b) : (a : Int) ≤ b := Int.ofNat_le.2 h

theorem fast_up {a : UInt8} (h : a ≤ q 0x9F ∨ q 0x9F < 0x80) (ha : 0x80 ≤ a) : 256 * (a.toNat : Int) - 65536 ≤ fast q := by
  have n1 := cat_nat (q 0x9F) (q 0x433)
  rcases u8_split (q 0x9F) 0x80 with k | k
  · have w : cat (q 0x9F) (q 0x433) < 0x8000 := by unfold cat; bv_decide
    have := a.toNat_lt
    unfold fast; rw [signed_dn w]; omega
  · have w := Soon.cat_up (b := q 0x433) k
    have h := UInt8.le_iff_toNat_le.1 (h.resolve_right fun x => u8_absurd x k)
    unfold fast; rw [signed_up w]; omega

theorem High.start (h : High r) (p : 0x28 ≤ (r 0x70A).toNat) : Above Kind.any.start 0 r := by
  refine ⟨?_, ?_, fun u => up ?_, up p⟩
  · have := h.climb.1; show (-0x7300 : Int) ≤ _; unfold drop; omega
  · have := fast_up (q := r) h.speed (by decide); exact this
  · refine h.pull.2.elim (fun k => UInt8.le_iff_toNat_le.1 k) fun k => ?_
    unfold fast at u; rw [k] at u; exact absurd u (by decide)

theorem pull_of (h : High r) (u : fast r < 0) : 30 ≤ (r 0x709).toNat := by
  refine h.pull.2.elim (fun k => UInt8.le_iff_toNat_le.1 k) fun k => ?_
  unfold fast at u; rw [k] at u; exact absurd u (by decide)

/-- What is known behind his routine; `p` is his place at the end of the frame. -/
def Way (n : Nat) (q : Ram) (p : Int) : Prop := Calm q ∨ ∃ (k : Kind) (m : Nat), Above k.start m q ∧ p < k.reach (n + 1) m

theorem Way.arch {p : Int} (h : Way n q p) (e : p = placeR r) (t : drop r = drop q) (w : fast q ≤ fast r) (g : fast r < 0 → r 0x709 = q 0x709) (d : r 0x70A = q 0x70A) : Arch (n + 1) r := by
  subst e
  rcases h with h | ⟨k, m, h, l⟩
  · refine .inl ⟨by rw [t]; exact h.1, fun u => ?_⟩
    have := h.2 (by omega)
    rw [t]; exact Int.le_trans (sq_mono (by omega) (by omega)) this
  · exact .inr ⟨k, m, ⟨by rw [t]; exact h.t, by have := h.w; omega, fun u => by rw [g u]; exact h.g (by omega), by rw [d]; exact h.d⟩, l⟩

/-- **His routine.** -/
theorem way_of (A : Arc n r) (R : Rise r q) (K : High q) (hp : placeR r' ≤ placeR r + 640) :
    Way n q (placeR r') ∧ 0x28 ≤ (q 0x70A).toNat ∧ (734720 ≤ placeR r → drop r ≤ drop q + 1535) := by
  have pq : 0x28 ≤ (q 0x70A).toNat := by
    cases R with
    | stand _ _ _ d => rw [d]; exact A.pull
    | jump _ d _ => omega
    | fly _ f => rw [f.d]; exact A.pull
  by_cases far : 734720 ≤ placeR r
  rotate_left
  · exact ⟨.inr ⟨.any, 0, High.start K pq, by simp only [Kind.reach]; omega⟩, pq, fun k => absurd k far⟩
  obtain ⟨S, B⟩ := A.rest far
  cases R with
  | stand was t w d =>
    have := (S was).1
    exact ⟨.inl ⟨by omega, fun u => by omega⟩, pq, fun _ => by omega⟩
  | jump was d how =>
    obtain ⟨s1, s2⟩ := S was
    obtain ⟨h1, h2⟩ := how (by omega)
    refine ⟨?_, pq, fun _ => by omega⟩
    by_cases late : 777728 ≤ placeR r
    · have := s2 late
      have v := fast_up (q := q) K.speed (by decide)
      rw [show (0xFB : UInt8).toNat = 251 from rfl] at v
      exact .inl (Calm.of 1280 (by omega) (by omega) (by omega))
    · rcases h2 s1 with ⟨a, b, g, d⟩ | ⟨a, b, g, d⟩
      · exact .inr ⟨.quick, 1, ⟨a, b, fun _ => up g, up d⟩, by simp only [Kind.reach]; omega⟩
      · exact .inr ⟨.slow, 1, ⟨a, b, fun _ => up g, up d⟩, by simp only [Kind.reach]; omega⟩
  | fly was f =>
    refine ⟨B.flight f (pull_of A.high) (by have := A.pull; omega) hp, pq, fun _ => ?_⟩
    have v := fast_up (q := r) A.high.speed (by decide)
    rw [show (0xFB : UInt8).toNat = 251 from rfl] at v
    have := f.t; omega

/-! ## The rest of the frame -/

theorem row_low (a : UInt8) : (0x30 ≤ a → 0x30 ≤ a &&& 0xF0) ∧ (0x80 ≤ a → 0x80 ≤ a &&& 0xF0) ∧ a ≤ (a &&& 0xF0) + 15 ∧ (a &&& 0xF0) ≤ 0xF0 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem bends_height (B : Bends q e) (one : q 0xB5 = 1) : e 0xB5 = 1 ∧ (0x30 ≤ q 0xCE → 0x3000 ≤ drop e) ∧ (0x80 ≤ q 0xCE → 0x8000 ≤ drop e) := by
  have one' := B.kept.1.trans one
  have key (v : UInt8) (h : v ≤ e 0xCE) : 256 * (v.toNat : Int) ≤ drop e := by
    rw [drop_ce one']; have := UInt8.le_iff_toNat_le.1 h; omega
  have c : e 0xCE = q 0xCE ∨ e 0xCE = q 0xCE &&& 0xF0 := B.how.elim (fun k => .inl k.1) (·.1)
  obtain ⟨r1, r2, _⟩ := row_low (q 0xCE)
  refine ⟨one', fun h => key 0x30 ?_, fun h => key 0x80 ?_⟩
  · rcases c with c | c <;> rw [c]
    · exact h
    · exact r1 h
  · rcases c with c | c <;> rw [c]
    · exact h
    · exact r2 h

theorem bends_drop (B : Bends q e) (page : q 0xB5 ≤ 1) : drop q ≤ drop e + 3840 := by
  have c : e 0xCE = q 0xCE ∨ e 0xCE = q 0xCE &&& 0xF0 := B.how.elim (fun k => .inl k.1) (·.1)
  have k : tall q ≤ tall e + 3840 ∧ tall e ≤ 0x81FFFF := by
    unfold tall high24; rw [B.kept.1, B.kept.2.1]
    generalize q 0xB5 = a at *; generalize q 0x416 = b at *; generalize q 0xCE = d at *
    rcases c with c | c <;> rw [c] <;> constructor <;> bv_decide
  have k1 := UInt32.le_iff_toNat_le.1 k.1
  have k2 := UInt32.le_iff_toNat_le.1 k.2
  rw [show (0x81FFFF : UInt32).toNat = 0x81FFFF from rfl] at k2
  rw [UInt32.toNat_add, show (3840 : UInt32).toNat = 3840 from rfl, Nat.mod_eq_of_lt (by omega)] at k1
  unfold drop; omega

/-- **The rest of the frame.** `hp`: his place at the end is that at the enemies. -/
theorem settle (W : Way n q (placeR r')) (K' : High r') (pq : 0x28 ≤ (q 0x70A).toNat) (page : q 0xB5 ≤ 1) (G : Went n q e r') (F : Free q → Skips q r')
    (hi : placeR q < 815872) : Arc (n + 1) r' ∧ drop q ≤ drop r' + 3840 := by
  have hp : placeR r' = placeR e := place_drift G.drift
  have near : placeR e ≤ placeR q + 256 ∧ placeR q ≤ placeR e + 256 := ⟨G.push.most, G.by1.low⟩
  -- the cells that both a stomp and no stomp leave
  have cells : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x709, 0x70A, 0x1D, 0x433] : List UInt16), r' i = e i := fun i hi => by
    rcases G.meets with a | ⟨S, _, _⟩
    · exact a i (by revert i; decide)
    · exact S.rest i (by revert i; decide)
  have dr : drop r' = drop e := drop_same fun i hi => cells i (by revert i; decide)
  have d' : r' 0x70A = q 0x70A := (cells _ (by decide)).trans G.bends.kept.2.2.2
  have g' : r' 0x709 = q 0x709 := (cells _ (by decide)).trans G.bends.kept.2.2.1
  have low := bends_drop G.bends page
  refine ⟨⟨K', by rw [d']; exact pq, fun far => ?_⟩, by omega⟩
  -- over the stairs, by the pole and above the screen there is nothing to land on
  have cases : Free q ∨ (q 0xB5 = 1 ∧ 0x30 ≤ q 0xCE ∧ (777728 ≤ placeR r' → 0x80 ≤ q 0xCE)) := by
    by_cases zero : q 0xB5 = 0
    · exact .inl (.inl zero)
    have one : q 0xB5 = 1 := by revert zero page; generalize q 0xB5 = u; intro a b; bv_decide
    by_cases post : 802816 ≤ placeR q
    · rcases u8_split (q 0xCE) 0xA0 with y | y
      · exact .inl (.inr (.inr ⟨⟨⟨by omega, by omega⟩, one⟩, y⟩))
      · exact .inr ⟨one, UInt8.le_trans (by decide) y, fun _ => UInt8.le_trans (by decide) y⟩
    · rcases u8_split (q 0xCE) 0x30 with y | y
      · exact .inl (.inr (.inl ⟨by omega, .inl ⟨y, by omega⟩⟩))
      · by_cases late : 777472 ≤ placeR q
        · rcases u8_split (q 0xCE) 0x80 with y' | y'
          · exact .inl (.inr (.inl ⟨by omega, .inr ⟨y, y', late⟩⟩))
          · exact .inr ⟨one, y, fun _ => y'⟩
        · exact .inr ⟨one, y, fun k => by omega⟩
  constructor
  · intro z
    rcases cases with f | ⟨one, y, y'⟩
    · exact absurd z (F f).air
    · obtain ⟨_, a, b⟩ := bends_height G.bends one
      rw [dr]; exact ⟨a y, fun k => b (y' k)⟩
  · rcases G.meets with a | ⟨S, early, seen⟩
    · have fe : fast r' = fast e := fast_same (a _ (by decide)) (a _ (by decide))
      rcases G.bends.how with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have dq : drop r' = drop q := dr.trans (drop_same fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl
          · exact G.bends.kept.1
          · exact h1
          · exact G.bends.kept.2.1)
        exact W.arch rfl dq (Int.le_of_eq (fe.trans (fast_same h2 h3)).symm) (fun _ => g') d'
      · rcases cases with f | ⟨one, y, _⟩
        · have sk := F f
          refine W.arch rfl (drop_same sk.high) (sk.slow.resolve_right fun k => ?_) (fun _ => g') d'
          rw [a _ (by decide)] at k
          rw [k] at h2; exact absurd h2 (by decide)
        · obtain ⟨_, b, _⟩ := bends_height G.bends one
          have b := b y
          have v := fast_up (q := e) h2 (by decide)
          rw [show (0xFE : UInt8).toNat = 254 from rfl] at v
          exact .inl (Calm.of 512 (by omega) (by omega) (by omega))
    · refine .inr ⟨.stomp, 0, ⟨?_, ?_, fun u => up (pull_of K' u), by rw [d']; exact up pq⟩, ?_⟩
      · show (-0x2000 : Int) ≤ _
        rw [dr]
        by_cases z : e 0xB5 = 0
        · have := low_page (seen z) z
          unfold drop; omega
        · have := page_nat8 (c := e 0xCE) (m := e 0x416) (show e 0xB5 ≤ 1 by rw [G.bends.kept.1]; exact page) z
          unfold drop tall; omega
      · have v := fast_up (q := r') (a := 0xFC) (.inl (by rw [S.up]; decide)) (by decide)
        exact v
      · rw [hp, px_place]
        have := (e 0x400).toNat_lt
        simp only [Kind.reach]; omega

#print axioms way_of
#print axioms settle
end Smb.Level.Surface.Arcs

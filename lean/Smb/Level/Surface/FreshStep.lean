import Smb.Level.Surface.FreshArc
import Smb.Level.Surface.FreshRun
import Smb.Level.Surface.PulledTick
import Smb.Level.Surface.LintelRun

/-!
# One step of a Mario who has not jumped, numbers only

`Drifting n r`: what is carried of a Mario who has not jumped since the exit pipe (`Steer.Fresh`), `n` movements after the goombas were loaded. He is not faster upwards than behind a stomp, and from
pixel 2870 on he stands, left of pixel 3041 or on the floor, or he is on one of the arcs of `FreshArc`. `Drifting.brisk`: from pixel 3143.5 on he falls at 4 pixels a frame, or stands on the floor.

`drift_step`: his routine (`Rise`) and the rest of the frame (`Went`, `Rests`) keep it. Over the last stairs no brick gives him a speed upwards (`Unlifted`, from `LintelRun`). One thing is asked for by name:

* `Tall r'`: while he has the speed that a stomp gives he is at `$CE` = `$68` or lower down (the goombas stay in their row, so it is `$8F` or lower: 6 frames behind a stomp at `$A6` at the most);
-/

/-! ## The numbers of 1-1 -/

/-- Pixel 2870: from here on `Arc` says more than `High`. -/
local notation "hills" => 734720
/-- Pixel 3003: the bricks are left of it. -/
local notation "bricks" => 768768
/-- Pixels 3040 and 3041: the end of the stairs. -/
local notation "stairs" => 778240
local notation "past" => 778496
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3143.5: from here on he falls fast. -/
local notation "fall_" => 804736
/-- Pixel 3156: the top of the pole's block carries him from here on. -/
local notation "block" => 807936

namespace Smb.Level.Surface.Arcs
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Skies Smb.Level.Surface.Steer

variable {n : Nat} {r s q e r' : Ram}

/-- He stands on something: left of pixel 3041, or on the floor. -/
def Set_ (r : Ram) : Prop := r 0x1D = 0 ∧ (placeR r < past ∧ 0x3000 ≤ drop r ∨ 0xB000 ≤ drop r)

/-- **The invariant.** -/
structure Drifting (n : Nat) (r : Ram) : Prop where
  slow : -1024 ≤ fast r
  /-- Fast upwards he is only behind a stomp, wherever he is. -/
  quick : fast r < -720 → ∃ m, Above Origin.stomp.start m r
  rest : hills ≤ placeR r → Set_ r ∨ r 0x1D ≠ 0 ∧ Drifts n r

/-- A stomp leaves him low enough. -/
def Tall (r' : Ram) : Prop := r' 0x9F = 0xFC → 0x6800 ≤ drop r'

theorem Drifting.wait (h : Drifting n r) : Drifting (n + 1) r := ⟨h.slow, h.quick, fun k => (h.rest k).imp id fun ⟨a, k, m, B, l⟩ =>
  ⟨a, k, m, B, by cases k <;> simp only [Origin.reach] at l ⊢ <;> omega⟩⟩

theorem fresh_pull (h : Steer.Fresh r) (K : High r) : (fast r < 0 → 0x28 ≤ (r 0x709).toNat) ∧ 0x28 ≤ (r 0x70A).toNat := by
  obtain ⟨a, b⟩ := h
  refine ⟨fun u => ?_, by rw [a]; decide⟩
  have := pull_of K u
  rcases b with b | b <;> rw [b] at this ⊢
  · exact absurd this (by decide)
  · decide

/-- Low and not rising: on `ledge`. -/
theorem Drifts.ledge (t : 0x3000 ≤ drop r) (w : 0 ≤ fast r) (d : r 0x70A = 0x28) (p : placeR r < past + 640) : Drifts n r :=
  ⟨.ledge, 0, ⟨t, w, fun u => by omega, by rw [d]; decide⟩, by simp only [Origin.reach]; omega⟩

theorem cat_b0 (a b : UInt8) : (0xB000 ≤ cat a b) = (0xB0 ≤ a) := by unfold cat; exact propext ⟨fun h => by bv_decide, fun h => by bv_decide⟩
private theorem row_b0 {u : UInt8} (h : 0xB0 ≤ u) : 0xB0 ≤ u &&& 0xF0 := by bv_decide
private theorem cat_fc (b : UInt8) : 0x8000 ≤ cat 0xFC b := by unfold cat; bv_decide
private theorem cat_sign (a b : UInt8) (h : 0x8000 ≤ cat a b) : 0x80 ≤ a := by unfold cat at h; bv_decide
/-- `$9F` is larger: he is not faster upwards. -/
theorem faster (a : 0x80 ≤ q 0x9F) (b : q 0x9F ≤ r' 0x9F) (c : r' 0x433 = q 0x433) : fast q ≤ fast r' := by
  have w := Soon.cat_up (b := q 0x433) a
  have w' := Soon.cat_up (b := q 0x433) (UInt8.le_trans a b)
  have := UInt8.le_iff_toNat_le.1 b
  unfold fast; rw [c, signed_up w, signed_up w', cat_nat, cat_nat]; omega
private theorem page_one {u : UInt8} (h : u ≠ 0) (k : u ≤ 1) : u = 1 := by bv_decide
/-- On the screen, in the floor's row or below it. -/
theorem drop_floor (h : r 0xB5 ≤ 1) : 0xB000 ≤ drop r ↔ r 0xB5 = 1 ∧ 0xB0 ≤ r 0xCE := by
  constructor
  · intro k
    obtain ⟨one, _⟩ := drop_cells h (by omega)
    rw [drop_one one] at k
    exact ⟨one, by rw [← cat_b0 _ (r 0x416)]; exact UInt16.le_iff_toNat_le.2 (by show 0xB000 ≤ _; omega)⟩
  · rintro ⟨one, y⟩
    rw [drop_ce one]
    have := UInt8.le_iff_toNat_le.1 y
    rw [show (0xB0 : UInt8).toNat = 176 from rfl] at this; omega

/-- Behind his movement, for a place `p` behind the frame: he is on an arc, or stands on the floor. -/
def Arcing (n : Nat) (q : Ram) (p : Int) : Prop := (∃ (k : Origin) (m : Nat), Above k.start m q ∧ p < k.reach (n + 1) m) ∨ (0xB000 ≤ drop q ∧ fast q = 0)

/-- **His routine.** -/
theorem Drifting.arcing (D : Drifting n r) (R : Rise r q) (qd : q 0x70A = 0x28) (far0 : hills ≤ placeR r)
    (hp : placeR r' ≤ placeR r + 640 ∨ placeR r' < 256 * (placeR r / 256 + 3)) : Arcing n q (placeR r') := by
  cases R with
  | jump _ d _ => rw [qd] at d; exact absurd d (by decide)
  | stand was t w _ =>
    rcases D.rest far0 with ⟨_, ⟨a, b⟩ | b⟩ | ⟨a, _⟩
    · exact .inl ⟨.ledge, 0, ⟨by rw [t]; exact b, by rw [w]; exact Int.le_refl _, fun u => by omega, by rw [qd]; decide⟩, by simp only [Origin.reach]; omega⟩
    · exact .inr ⟨by rw [t]; exact b, w⟩
    · exact absurd was a
  | fly was f =>
    rcases D.rest far0 with ⟨a, _⟩ | ⟨_, d⟩
    · exact absurd a was
    · exact .inl (d.flight f hp)

/-- In the air he is above the floor's row. -/
theorem air_floor (V' : Rove r') (z : r' 0x1D ≠ 0) (k : 0xB000 ≤ drop r') : False := by
  obtain ⟨one, y⟩ := (drop_floor V'.page).1 k
  exact u16_absurd ((V'.grounded one).air z) (by show 0xB000 ≤ cat _ _; rw [cat_b0]; exact y)

/-- **He goes on as his routine left him**, or faster downwards. -/
theorem Arcing.keep (W : Arcing n q (placeR r')) (V' : Rove r') (pg : fast r' < 0 → 0x28 ≤ (r' 0x709).toNat) (pd : 0x28 ≤ (r' 0x70A).toNat) (z : r' 0x1D ≠ 0) (t : drop r' = drop q)
    (w : fast q ≤ fast r') : r' 0x1D ≠ 0 ∧ Drifts (n + 1) r' := by
  rcases W with ⟨k, m, h, l⟩ | ⟨h, _⟩
  · have g : k.start.g = 0x28 := by cases k <;> rfl
    have d : k.start.d = 0x28 := by cases k <;> rfl
    exact ⟨z, k, m, ⟨by rw [t]; exact h.t, Int.le_trans h.w w, fun u => by have := pg u; omega, by omega⟩, l⟩
  · exact (air_floor V' z (by omega)).elim

/-- **Where the map is sparse.** -/
theorem Arcing.sparse (W : Arcing n q (placeR r')) (hn : n ≤ 401) (V' : Rove r') (pg : fast r' < 0 → 0x28 ≤ (r' 0x709).toNat) (pd : 0x28 ≤ (r' 0x70A).toNat) (S : Rests q r')
    (fc : r' 0x9F = 0xFC → fast q ≤ fast r') : Set_ r' ∨ r' 0x1D ≠ 0 ∧ Drifts (n + 1) r' := by
  obtain ⟨a, b⟩ := S
  by_cases z : r' 0x1D = 0
  · obtain ⟨one, k | ⟨k1, k2, k3⟩⟩ := b z
    · exact .inl ⟨z, .inr ((drop_floor V'.page).2 ⟨one, k⟩)⟩
    · refine absurd k3 (UInt8.not_lt.2 ?_)
      have low : 0xA500 ≤ drop q := W.elim (fun W => (Origin.low_at W (by omega) k1).1) fun k => by omega
      rw [drop_ce k2] at low
      have := (q 0x416).toNat_lt
      exact UInt8.le_iff_toNat_le.2 (by show 165 ≤ _; omega)
  · obtain ⟨h, w⟩ := a z
    exact .inr (W.keep V' pg pd z (drop_same h) (w.elim id fc))

/-- Behind the collision, where he is on the screen. -/
structure Struck_ (q r' : Ram) : Prop where
  low : 0x3000 ≤ drop r'
  floor : 0xB0 ≤ q 0xCE → 0xB000 ≤ drop r'
  /-- Nothing has touched him, or his rise has been stopped. -/
  how : (drop r' = drop q ∧ fast r' = fast q) ∨ (-512 ≤ fast r' ∧ r' 0x9F ≠ 0xFC)

/-- **At the stairs, or on the floor behind them.** -/
theorem Arcing.stairs (W : Arcing n q (placeR r')) (V' : Rove r') (F1 : Steer.Fresh r')
    (pg : fast r' < 0 → 0x28 ≤ (r' 0x709).toNat) (pd : 0x28 ≤ (r' 0x70A).toNat) (hp : placeR r' ≤ placeR r + 640 ∨ placeR r' < 256 * (placeR r / 256 + 3)) (near : placeR r' ≤ placeR q + 256)
    (lo : placeR r ≤ placeR q + 640) (one : q 0xB5 = 1) (y30 : 0x30 ≤ q 0xCE) (S : Struck_ q r') (deep : stairs ≤ placeR q → 0xB0 ≤ q 0xCE) (B : Under q → Unlifted q r') : Set_ r' ∨ r' 0x1D ≠ 0 ∧ Drifts (n + 1) r' := by
  by_cases z : r' 0x1D = 0
  · refine .inl ⟨z, ?_⟩
    by_cases k : stairs ≤ placeR q
    · exact .inr (S.floor (deep k))
    · exact .inl ⟨by omega, S.low⟩
  have k : placeR q < stairs := Int.not_le.1 fun k => air_floor V' z (S.floor (deep k))
  rcases S.how with ⟨h1, h2⟩ | ⟨w, no⟩
  · exact .inr (W.keep V' pg pd z h1 (Int.le_of_eq h2.symm))
  by_cases u : 0 ≤ fast r'
  · exact .inr ⟨z, Drifts.ledge S.low u F1.1 (by omega)⟩
  have u : fast r' < 0 := by omega
  by_cases b : bricks ≤ placeR r
  · have u9 : 0x80 ≤ r' 0x9F := by unfold fast at u; exact cat_sign _ _ (signed_neg.1 u)
    rcases B ⟨one, by omega, k, y30, UInt8.not_le.1 fun y => air_floor V' z (S.floor y)⟩ u9 with f | l
    · exact absurd f no
    · exact .inr (W.keep V' pg pd z (drop_same fun i hi => l.2.2 i (by revert i; decide)) (faster l.1 l.2.1 (l.2.2 _ (by decide))))
  · exact .inr ⟨z, .brick, 0, ⟨S.low, w, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩, by simp only [Origin.reach]; omega⟩

/-- Where the map is not sparse. -/
theorem not_sparse (sp : ¬ Sparse q) (page : q 0xB5 ≤ 1) (lo : 733952 ≤ placeR q) (hi : placeR q < 815872) :
    q 0xB5 = 1 ∧ 0x30 ≤ q 0xCE ∧ (stairs ≤ placeR q → 0xB0 ≤ q 0xCE) := by
  have one : q 0xB5 = 1 := page_one (fun z => sp (.inl (.inl z))) page
  have west : placeR q < columns := Int.not_le.1 fun k => sp (.inr (.inr ⟨⟨by omega, by omega⟩, one⟩))
  have y30 : 0x30 ≤ q 0xCE := UInt8.not_lt.1 fun k => sp (.inl (.inr (.inl ⟨west, .inl ⟨k, lo⟩⟩)))
  refine ⟨one, y30, fun k => UInt8.not_lt.1 fun y => ?_⟩
  rcases u8_split (q 0xCE) 0x80 with y' | y'
  · exact sp (.inl (.inr (.inl ⟨west, .inr ⟨y30, y', by omega⟩⟩)))
  · exact sp (.inr (.inl ⟨one, ⟨k, west⟩, y', y⟩))

theorem bends_struck (B : Bends q e) (one : q 0xB5 = 1) (y30 : 0x30 ≤ q 0xCE) (e1 : r' 0xB5 = e 0xB5) (page : r' 0xB5 ≤ 1) (e2 : r' 0xCE = e 0xCE) (dr : drop r' = drop e) (fe : fast r' = fast e)
    (e9 : r' 0x9F = e 0x9F) : Struck_ q r' := by
  have ce : e 0xCE = q 0xCE ∨ e 0xCE = q 0xCE &&& 0xF0 := B.how.elim (fun k => .inl k.1) (·.1)
  obtain ⟨_, hy, _⟩ := bends_height B one
  refine ⟨by rw [dr]; exact hy y30, fun y => (drop_floor page).2 ⟨e1.trans (B.kept.1.trans one), ?_⟩, ?_⟩
  · rw [e2]
    rcases ce with c | c <;> rw [c]
    · exact y
    · exact row_b0 y
  rcases B.how with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
  · refine .inl ⟨?_, fe.trans (fast_same h2 h3)⟩
    rw [dr]
    refine drop_same fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact B.kept.1
    · exact h1
    · exact B.kept.2.1
  · have w := fast_up (q := e) h2 (by decide)
    rw [show (0xFE : UInt8).toNat = 254 from rfl] at w
    exact .inr ⟨by rw [fe]; omega, fun k => by rw [e9] at k; rw [k] at h2; exact absurd h2 (by decide)⟩

/-- `Drifting.slow` and `Drifting.quick` over his routine. -/
theorem Drifting.speeds (D : Drifting n r) (R : Rise r q) (qd : q 0x70A = 0x28) : -1024 ≤ fast q ∧ (fast q < -720 → ∃ m, Above Origin.stomp.start m q) := by
  cases R with
  | stand _ _ w _ => exact ⟨by omega, fun k => by omega⟩
  | jump _ d _ => rw [qd] at d; exact absurd d (by decide)
  | fly _ f =>
    have w := f.w; have := D.slow
    refine ⟨by omega, fun k => ?_⟩
    obtain ⟨m, h⟩ := D.quick (by omega)
    exact ⟨m + 1, h.flight f (by decide) (by decide)⟩

/-- He goes on with the same height and speed. -/
theorem above_same {a : Start} {m : Nat} (g0 : a.g = 0x28) (d0 : a.d = 0x28) (h : Above a m q) (t : drop r' = drop q) (w : fast r' = fast q) (pg : fast r' < 0 → 0x28 ≤ (r' 0x709).toNat) (pd : 0x28 ≤ (r' 0x70A).toNat) : Above a m r' :=
  ⟨by rw [t]; exact h.t, by rw [w]; exact h.w, fun u => by have := pg u; omega, by omega⟩

/-- A stomp. -/
theorem stomp_step {v : UInt8} (M : Hits.Stomped v e r') (early : 2 * Push.px e < 5612 + n) (pe : placeR r' = placeR e) (row' : r' 0x1D = 0 → fast r' = 0)
    (pg : fast r' < 0 → 0x28 ≤ (r' 0x709).toNat) (pd : 0x28 ≤ (r' 0x70A).toNat) (T : Tall r') : Drifting (n + 1) r' := by
  have v : (-1024 : Int) ≤ fast r' := fast_up (q := r') (a := 0xFC) (.inl (by rw [M.up]; decide)) (by decide)
  have u : fast r' < 0 := by unfold fast; rw [signed_neg, M.up]; exact cat_fc _
  have A : Above Origin.stomp.start 0 r' := ⟨T M.up, v, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩
  refine ⟨v, fun _ => ⟨0, A⟩, fun _ => .inr ⟨fun z => by have := row' z; omega, .stomp, 0, A, ?_⟩⟩
  · rw [pe, px_place]; have := (e 0x400).toNat_lt; simp only [Origin.reach]; omega

/-- **The rest of the frame.** `r` is before it, `q` behind his movement, `e` at the enemies, `r'` at the end. -/
theorem drift_step (D : Drifting n r) (R : Rise r q) (F1 : Steer.Fresh r') (K' : High r') (A' : Arc (n + 1) r') (hn : n ≤ 401) (row' : r' 0x1D = 0 → fast r' = 0)
    (page : q 0xB5 ≤ 1) (V' : Rove r') (G : Went n q e r') (S : Sparse q → Rests q r') (hp : placeR r' ≤ placeR r + 640 ∨ placeR r' < 256 * (placeR r / 256 + 3))
    (lo : placeR r ≤ placeR q + 640) (hi : placeR q < 815872) (T : Tall r') (B : ¬ Sparse q → Under q → Unlifted q r') : Drifting (n + 1) r' := by
  have pe : placeR r' = placeR e := place_drift G.drift
  have near : placeR e ≤ placeR q + 256 := G.push.most
  obtain ⟨pg, pd⟩ := fresh_pull F1 K'
  -- the cells that both a stomp and no stomp leave
  have d1 : r' 0x70A = e 0x70A := by
    rcases G.meets with a | ⟨S, _, _⟩
    · exact a _ (by decide)
    · exact S.rest _ (by decide)
  have qd : q 0x70A = 0x28 := by rw [← G.bends.kept.2.2.2, ← d1]; exact F1.1
  obtain ⟨q_slow, q_quick⟩ := D.speeds R qd
  rcases G.meets with same | ⟨M, early, _⟩
  rotate_left
  · exact stomp_step M early pe row' pg pd T
  have fe : fast r' = fast e := fast_same (same _ (by decide)) (same _ (by decide))
  have slow : -1024 ≤ fast r' := by
    rw [fe]
    rcases G.bends.how with ⟨_, h2, h3⟩ | ⟨_, h2⟩
    · rw [fast_same h2 h3]; exact q_slow
    · have := fast_up (q := e) h2 (by decide); rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega
  have quick : fast r' < -720 → ∃ m, Above Origin.stomp.start m r' := fun k => by
    rcases G.bends.how with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
    · have fq : fast e = fast q := fast_same h2 h3
      obtain ⟨m, h⟩ := q_quick (by omega)
      refine ⟨m, above_same rfl rfl h ?_ (fe.trans fq) pg pd⟩
      refine (drop_same fun i hi => same i (by revert i; decide)).trans (drop_same fun i hi => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact G.bends.kept.1
      · exact h1
      · exact G.bends.kept.2.1
    · have := fast_up (q := e) h2 (by decide); rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega
  refine ⟨slow, quick, fun far => ?_⟩
  by_cases far0 : hills ≤ placeR r
  rotate_left
  · by_cases z : r' 0x1D = 0
    · exact .inl ⟨z, .inl ⟨by omega, ((A'.rest far).1 z).1⟩⟩
    · exact .inr ⟨z, Drifts.any K' slow pg pd (by omega)⟩
  have W : Arcing n q (placeR r') := D.arcing R qd far0 hp
  by_cases sp : Sparse q
  · refine W.sparse hn V' pg pd (S sp) fun w => ?_
    rw [fe]
    rcases G.bends.how with ⟨_, h2, h3⟩ | ⟨_, h2⟩
    · exact Int.le_of_eq (fast_same h2 h3).symm
    · rw [← same _ (by decide), w] at h2; exact absurd h2 (by decide)
  obtain ⟨one, y30, deep⟩ := not_sparse sp page (by omega) hi
  exact W.stairs V' F1 pg pd hp (by omega) lo one y30 (bends_struck G.bends one y30 (same _ (by decide)) V'.page (same _ (by decide)) (drop_same fun i hi => same i (by revert i; decide)) fe (same _ (by decide)))
    deep (B sp)

/-- **From pixel 3143.5 on** he stands on the floor, or falls at 4 pixels a frame. -/
theorem Drifting.falls (D : Drifting n r) (hn : n ≤ 402) (p : fall_ ≤ placeR r) : (r 0x1D = 0 ∧ 0xB000 ≤ drop r) ∨ (r 0x1D ≠ 0 ∧ 1024 ≤ fast r) :=
  (D.rest (by omega)).imp (fun ⟨a, b⟩ => ⟨a, b.resolve_left fun k => by omega⟩) fun ⟨a, d⟩ => ⟨a, Origin.fast d hn p⟩

#print axioms drift_step
#print axioms Drifting.falls
end Smb.Level.Surface.Arcs

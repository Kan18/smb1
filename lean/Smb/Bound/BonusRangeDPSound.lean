import Smb.Bound.BonusRangeDPBounds

/-!
# The bonus room's range search is sound

Every state a box stands for moves, under every input, into a box of the next layer, or into a state that can't fire
the side pipe in the frames left, or it fires an event that the search records.
-/

namespace Smb.Goal.BonusDP
open Smb Smb.Movement Smb.Goal.BonusRoom

/-! ## Boxes -/

theorem b_pk (a b c d : UInt8) : b0 (pk a b c d) = a ∧ b1 (pk a b c d) = b ∧ b2 (pk a b c d) = c ∧ b3 (pk a b c d) = d := by
  unfold b0 b1 b2 b3 pk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

def inBoxE (e : UInt32) (p q : UInt8) : Prop := b0 e ≤ p ∧ p ≤ b1 e ∧ b2 e ≤ q ∧ q ≤ b3 e

theorem min_le_of (a b p : UInt8) (h : a ≤ p) : min a b ≤ p := by revert h; bv_decide
theorem min_le_of' (a b p : UInt8) (h : b ≤ p) : min a b ≤ p := by revert h; bv_decide
theorem le_max_of (a b p : UInt8) (h : p ≤ a) : p ≤ max a b := by revert h; bv_decide
theorem le_max_of' (a b p : UInt8) (h : p ≤ b) : p ≤ max a b := by revert h; bv_decide

theorem inBox_hull_l (e n : UInt32) (p q : UInt8) (h : inBoxE e p q) : inBoxE (hull e n) p q := by
  unfold hull inBoxE at *
  obtain ⟨c0, c1, c2, c3⟩ := b_pk (min (b0 e) (b0 n)) (max (b1 e) (b1 n)) (min (b2 e) (b2 n)) (max (b3 e) (b3 n))
  rw [c0, c1, c2, c3]
  exact ⟨min_le_of _ _ _ h.1, le_max_of _ _ _ h.2.1, min_le_of _ _ _ h.2.2.1, le_max_of _ _ _ h.2.2.2⟩

theorem inBox_hull_r (e n : UInt32) (p q : UInt8) (h : inBoxE n p q) : inBoxE (hull e n) p q := by
  unfold hull inBoxE at *
  obtain ⟨c0, c1, c2, c3⟩ := b_pk (min (b0 e) (b0 n)) (max (b1 e) (b1 n)) (min (b2 e) (b2 n)) (max (b3 e) (b3 n))
  rw [c0, c1, c2, c3]
  exact ⟨min_le_of' _ _ _ h.1, le_max_of' _ _ _ h.2.1, min_le_of' _ _ _ h.2.2.1, le_max_of' _ _ _ h.2.2.2⟩

/-- A layer stands for `t`. -/
def Covers (h : Layer) (t : T) : Prop := ∃ e, h[keyOf t]? = some e ∧ inBoxE e t.pos.toUInt8 t.s.f

theorem addEntry_mono (h : Layer) (k : T) (n : UInt32) (t : T) (hc : Covers h t) : Covers (addEntry h k n) t := by
  obtain ⟨e, he, hb⟩ := hc
  unfold addEntry Covers
  rw [Std.HashMap.getElem?_insert]
  by_cases hk : k = keyOf t
  · subst hk; simp only [beq_self_eq_true, ↓reduceIte, he, Option.some.injEq, exists_eq_left']
    exact inBox_hull_l _ _ _ _ hb
  · have : (k == keyOf t) = false := by simpa using hk
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ⟨e, he, hb⟩

theorem addEntry_new (h : Layer) (k : T) (n : UInt32) (t : T) (hk : keyOf t = k) (hb : inBoxE n t.pos.toUInt8 t.s.f) :
    Covers (addEntry h k n) t := by
  subst hk
  unfold addEntry Covers
  rw [Std.HashMap.getElem?_insert]
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
  split
  · exact hb
  · exact inBox_hull_r _ _ _ _ hb

/-! ## The search only grows -/

def AccLe (a b : Acc) : Prop := (a.bad = true → b.bad = true) ∧ ∀ t, Covers a.h t → Covers b.h t

theorem AccLe.refl (a : Acc) : AccLe a a := ⟨id, fun _ => id⟩
theorem AccLe.trans {a b c : Acc} (h1 : AccLe a b) (h2 : AccLe b c) : AccLe a c :=
  ⟨fun h => h2.1 (h1.1 h), fun t h => h2.2 t (h1.2 t h)⟩

theorem addBox_le (rt : Array Nat) (rem : Nat) (a : Acc) (r : T) (plo phi flo fhi : UInt8) :
    AccLe a (addBox rt rem a r plo phi flo fhi) := by
  obtain ⟨h, bad⟩ := a
  unfold addBox
  dsimp only
  split
  · exact ⟨fun hb => by simp only at hb; simp [hb], fun t hc => hc⟩
  · split
    · exact AccLe.refl _
    · exact ⟨id, fun t hc => addEntry_mono _ _ _ t hc⟩

theorem piece_le (rt : Array Nat) (rem : Nat) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc) :
    AccLe a (piece rt rem i k p0 p1 q0 q1 z a) := by
  unfold piece
  dsimp only
  split
  · exact ⟨fun _ => rfl, fun _ h => h⟩
  · exact addBox_le _ _ _ _ _ _ _ _

theorem splitP_le (rt : Array Nat) (rem : Nat) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc) :
    AccLe a (splitP rt rem i k v p0 p1 q0 q1 z a) := by
  unfold splitP
  dsimp only
  split
  · exact AccLe.trans (piece_le ..) (piece_le ..)
  · exact piece_le ..

theorem stepBox_le (rt : Array Nat) (rem : Nat) (k : T) (e : UInt32) (a : Acc) (i : In) :
    AccLe a (stepBox rt rem k e a i) := by
  unfold stepBox
  dsimp only
  split
  · exact splitP_le ..
  · split
    · exact AccLe.trans (splitP_le ..) (splitP_le ..)
    · exact splitP_le ..

theorem foldl_le {α : Type} (f : Acc → α → Acc) (hf : ∀ a x, AccLe a (f a x)) (l : List α) (a : Acc) :
    AccLe a (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact AccLe.refl _
  | cons x l ih => exact AccLe.trans (hf a x) (ih _)

theorem stepAll_le (rt : Array Nat) (rem : Nat) (a : Acc) (k : T) (e : UInt32) : AccLe a (stepAll rt rem a k e) := by
  unfold stepAll
  rw [← Array.foldl_toList]
  exact foldl_le _ (fun a i => stepBox_le rt rem k e a i) _ _

/-! ## What every reachable state keeps -/

theorem setPrevA_g (i : In) (t : T) : (setPrevA i t).s.g = t.s.g := rfl
theorem setPrevA_gfall (i : In) (t : T) : (setPrevA i t).s.gfall = t.s.gfall := rfl
theorem setPrevA_vy (i : In) (t : T) : (setPrevA i t).s.vy = t.s.vy := rfl
theorem setPrevA_vf (i : In) (t : T) : (setPrevA i t).s.vf = t.s.vf := rfl

def Good (t : T) : Prop := t.evt = 0 ∧ speedOk t.s.v = true ∧ VelInv t.s ∧ t.pos.toNat < 2 ^ 24

theorem tFall_velinv (X : T) (h : VelInv X.s) (hg : X.s.st ≠ 0 → X.s.vy < 0x80 → X.s.g = X.s.gfall) : VelInv (tFall X).s := by
  by_cases hst : X.s.st = 0
  · have : tFall X = X := by
      unfold tFall; simp only [hst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [this]; exact h
  obtain ⟨f1, f2, f3, f4⟩ := tFall_vel X hst
  unfold VelInv; rw [f1, f2, f3, f4]; exact fallV_ok _ _ _ _ h (hg hst)

theorem good_step (x : In) (t : T) (hg : Good t) (he : (tStep bonusMap x t).evt = 0) : Good (tStep bonusMap x t) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨he, ?_, ?_, ?_⟩
  · have hs := s3_step x t g2
    have hv3 : (midOf x t).s.v = (s3Of (pre x t) t.coll).v := by rw [midOf_mk]
    rcases tStep_push x t with ⟨_, hv⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv]
    · rw [hv3]; exact hs.1
    · decide
    · decide
  · obtain ⟨m1, -, -, -, m5⟩ := midOf_vert x t g3
    have f1 := tFall_velinv _ m1 m5
    rw [tStep_eq]; unfold tail
    obtain ⟨-, v1, v2, v3, v4, v5, v6⟩ := collide_push bonusMap x.down (setPrevA x (tFall (midOf x t)))
    unfold VelInv at *
    rw [setPrevA_g] at v4; rw [setPrevA_gfall] at v5; rw [setPrevA_vy, setPrevA_vf] at v6
    rcases v6 with ⟨w1, w2⟩ | w | w
    · rw [w1, w2, v4, v5]; exact f1
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inr w)
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inl w)
  · rcases tStep_push x t with ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp]
    · rw [midOf_pos_eq]; exact movePos_lt _ _
    · exact lt24_mask _
    · exact lt24_mask _

/-! ## Pruning drops only dead states -/

theorem keyOf_fields {t r : T} (h : keyOf t = keyOf r) :
    t.s.v = r.s.v ∧ t.yh = r.yh ∧ t.s.y = r.s.y ∧ t.s.ysub = r.s.ysub ∧ t.pos &&& 0xFFFFFF00 = r.pos &&& 0xFFFFFF00 := by
  have hp := congrArg (·.pos) h
  simp only [keyOf, setLow] at hp
  have e : ∀ x : UInt32, (x &&& 0xFFFFFF00 ||| (0 : UInt8).toUInt32) = x &&& 0xFFFFFF00 := by intro x; bv_decide
  rw [e, e] at hp
  exact ⟨congrArg (·.s.v) h, congrArg (·.yh) h, congrArg (·.s.y) h, congrArg (·.s.ysub) h, hp⟩

theorem rampRow_get (rem : Nat) (v : UInt8) : (rampRow rem)[v.toNat]! = rampOf v rem := by
  unfold rampRow
  rw [getElem!_pos _ _ (by simp [v.toNat_lt])]
  simp

theorem pos_split (t : T) : t.pos.toNat = (t.pos &&& 0xFFFFFF00).toNat + t.pos.toUInt8.toNat := by
  have : t.pos = (t.pos &&& 0xFFFFFF00) + t.pos.toUInt8.toUInt32 := by bv_decide
  conv => lhs; rw [this]
  rw [UInt32.toNat_add]
  have h1 : (t.pos &&& 0xFFFFFF00).toNat + t.pos.toUInt8.toUInt32.toNat < 2 ^ 32 := by
    have := (t.pos &&& 0xFFFFFF00).toNat_lt
    have h2 : (t.pos &&& 0xFFFFFF00) ≤ 0xFFFFFF00 := by bv_decide
    have := UInt32.le_iff_toNat_le.mp h2
    have := t.pos.toUInt8.toNat_lt
    simp only [UInt8.toNat_toUInt32] at *
    simp only [show (0xFFFFFF00 : UInt32).toNat = 0xFFFFFF00 from rfl] at *
    omega
  rw [Nat.mod_eq_of_lt h1, UInt8.toNat_toUInt32]

theorem xPruned_dead (rem : Nat) (hrem : rem ≤ 110) (r : T) (phi : UInt8) (h : xPruned (rampRow rem) r phi = true)
    (t : T) (hk : keyOf t = keyOf r) (hp : t.pos.toUInt8 ≤ phi) (hg : Good t) : ¬ CanFire rem t := by
  intro hc
  obtain ⟨k1, -, -, -, k5⟩ := keyOf_fields hk
  unfold xPruned at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [rampRow_get] at h2
  have hpos := pos_split t
  rw [k5] at hpos
  have hp' := UInt8.le_iff_toNat_le.mp hp
  have := t.pos.toUInt8.toNat_lt
  have hr1 : (r.pos &&& 0xFFFFFF00).toNat ≤ r.pos.toNat := by
    have : (r.pos &&& 0xFFFFFF00) ≤ r.pos := by bv_decide
    exact UInt32.le_iff_toNat_le.mp this
  have hr2 := UInt32.lt_iff_toNat_lt.mp h1
  simp only [show (0x3E0000 : UInt32).toNat = 0x3E0000 from rfl] at hr2
  have hsq : sq t.pos = t.pos.toNat := by unfold sq; split <;> omega
  obtain ⟨g1, g2, -, g4⟩ := hg
  have := x_claim rem t g1 g2 g4 (by omega) (by omega) hc
  rw [hsq, k1] at this
  have hr : rampOf r.s.v rem = rampOf.go (pvN r.s.v) rem := rfl
  rw [← hr] at this
  unfold need at *
  omega

theorem yPruned_dead (rem : Nat) (hrem : rem ≤ 110) (r : T) (h : yPruned rem r = true)
    (t : T) (hk : keyOf t = keyOf r) (hg : Good t) : ¬ CanFire rem t := by
  intro hc
  obtain ⟨-, k2, k3, k4, -⟩ := keyOf_fields hk
  unfold yPruned at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hY : Y24 t = 65536 + r.s.y.toNat * 256 + r.s.ysub.toNat := by
    unfold Y24; rw [k2, k3, k4, h1]; rfl
  have hsy : sy t = Y24 t := by unfold sy; have := r.s.y.toNat_lt; have := r.s.ysub.toNat_lt; split <;> omega
  obtain ⟨g1, -, g3, -⟩ := hg
  have := y_claim rem t g1 g3 (by omega) (by omega) hc
  unfold vcap at *
  omega

/-! ## Each piece lands in the next layer -/

/-- After `b`, a frame `x` from `t` is accounted for: it fires nothing, and lands in `b` or in a dead state. -/
def Handles (rem : Nat) (b : Acc) (t : T) (x : In) : Prop :=
  b.bad = false → (tStep bonusMap x t).evt ≠ 1 ∧
    ((tStep bonusMap x t).evt = 0 → Covers b.h (tStep bonusMap x t) ∨ ¬ CanFire rem (tStep bonusMap x t))

theorem Handles.mono {rem : Nat} {a b : Acc} {t : T} {x : In} (hab : AccLe a b) (h : Handles rem a t x) : Handles rem b t x := by
  intro hb
  have ha : a.bad = false := by
    cases h' : a.bad
    · rfl
    · rw [hab.1 h'] at hb; cases hb
  obtain ⟨h1, h2⟩ := h ha
  exact ⟨h1, fun h0 => (h2 h0).imp (hab.2 _) id⟩

theorem shift_in (lo p p0 p1 : UInt8) (h0 : p0 ≤ p) (h1 : p ≤ p1) (hw : lo.toNat + (p1 - p0).toNat ≤ 255) :
    lo ≤ lo + (p - p0) ∧ lo + (p - p0) ≤ lo + (p1 - p0) := by
  have hw' : lo.toUInt16 + (p1 - p0).toUInt16 ≤ 255 := by
    rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]; simp only [UInt8.toNat_toUInt16, show (255 : UInt16).toNat = 255 from rfl]; omega
  revert hw' h0 h1; bv_decide

theorem lowP_setLow' (t : T) (p q : UInt8) : (setLow t p q).pos.toUInt8 = p := lowP_setLow t p q

theorem keyOf_setLow (t : T) (p q : UInt8) : keyOf (setLow t p q) = keyOf t := by
  unfold keyOf; exact setLow_setLow t p q 0 0

theorem addBox_spec (rem : Nat) (hrem : rem ≤ 110) (a : Acc) (r0 : T) (plo phi flo fhi : UInt8) (t' : T)
    (hk : keyOf t' = keyOf r0) (he : t'.evt = r0.evt) (hin : inBoxE (pk plo phi flo fhi) t'.pos.toUInt8 t'.s.f)
    (hphi : t'.pos.toUInt8 ≤ phi) (hg : t'.evt = 0 → Good t')
    (hb : (addBox (rampRow rem) rem a r0 plo phi flo fhi).bad = false) :
    t'.evt ≠ 1 ∧ (t'.evt = 0 → Covers (addBox (rampRow rem) rem a r0 plo phi flo fhi).h t' ∨ ¬ CanFire rem t') := by
  obtain ⟨h, bad⟩ := a
  unfold addBox at hb ⊢
  dsimp only at hb ⊢
  rw [he]
  by_cases h1 : (r0.evt != 0) = true
  · simp only [h1, ↓reduceIte] at hb ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
    simp only [bne_iff_ne, ne_eq] at h1
    exact ⟨hb.2, fun h0 => absurd h0 h1⟩
  · simp only [h1, ↓reduceIte, Bool.false_eq_true] at hb ⊢
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1
    refine ⟨by rw [h1]; decide, fun h0 => ?_⟩
    have hg' := hg (he.trans h0)
    by_cases h2 : (xPruned (rampRow rem) r0 phi || yPruned rem r0) = true
    · simp only [h2, ↓reduceIte]
      right
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact xPruned_dead rem hrem r0 phi h2 t' hk hphi hg'
      · exact yPruned_dead rem hrem r0 h2 t' hk hg'
    · simp only [h2, ↓reduceIte, Bool.false_eq_true]
      exact Or.inl (addEntry_new _ _ _ _ hk hin)

theorem piece_handles (rem : Nat) (hrem : rem ≤ 110) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc)
    (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) : Handles rem (piece (rampRow rem) rem i k p0 p1 q0 q1 z a) (setLow k p q) i := by
  intro hb
  unfold piece at hb ⊢
  dsimp only at hb ⊢
  by_cases hc : (decide ((tStep bonusMap i (setLow k p0 q0)).pos.toUInt8.toNat + (p1 - p0).toNat > 255) ||
      !z && decide ((tStep bonusMap i (setLow k p0 q0)).s.f.toNat + (q1 - q0).toNat > 255)) = true
  · simp only [hc, ↓reduceIte] at hb; cases hb
  simp only [hc, ↓reduceIte, Bool.false_eq_true] at hb ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and,
    Nat.not_lt] at hc
  obtain ⟨hw1, hw2⟩ := hc
  have hwf : Zc i k.s = false → (tStep bonusMap i (setLow k p0 q0)).s.f.toNat + (q1 - q0).toNat ≤ 255 := by
    intro h; rw [← hz] at h; exact hw2 h
  have hsh := tStep_shift bonusMap i k p p0 p1 q q0 q1 q0 hp0 hp1
    (fun h => by rw [← hz] at h; exact ⟨(hq h).1, (hq h).2, rfl⟩) hw1 hwf
  have hgood : (tStep bonusMap i (setLow k p q)).evt = 0 → Good (tStep bonusMap i (setLow k p q)) :=
    fun h0 => good_step i _ hg h0
  rw [hsh] at hgood ⊢
  rw [← hz] at hgood ⊢
  generalize tStep bonusMap i (setLow k p0 q0) = r0 at hb hw1 hw2 hgood ⊢
  obtain ⟨c0, c1, c2, c3⟩ := b_pk r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f (if z then r0.s.f else r0.s.f + (q1 - q0))
  have sp := shift_in r0.pos.toUInt8 p p0 p1 hp0 hp1 hw1
  apply addBox_spec rem hrem a r0 _ _ _ _ _ (keyOf_setLow _ _ _) rfl _ (by rw [lowP_setLow]; exact sp.2) hgood hb
  unfold inBoxE
  rw [c0, c1, c2, c3, lowP_setLow, lowF_setLow]
  refine ⟨sp.1, sp.2, ?_⟩
  cases z
  · obtain ⟨hq1, hq2⟩ := hq rfl
    have sq' := shift_in r0.s.f q q0 q1 hq1 hq2 (hw2 rfl)
    exact ⟨sq'.1, sq'.2⟩
  · exact ⟨UInt8.le_refl _, UInt8.le_refl _⟩

theorem splitP_handles (rem : Nat) (hrem : rem ≤ 110) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc)
    (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) : Handles rem (splitP (rampRow rem) rem i k v p0 p1 q0 q1 z a) (setLow k p q) i := by
  unfold splitP
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hth, hlt⟩, hle⟩ := hc
    by_cases hpt : p < (0 : UInt8) - v <<< 4
    · exact Handles.mono (piece_le ..) (piece_handles rem hrem i k p0 _ q0 q1 z a hz p q hp0 (by
        revert hpt hth; bv_decide) hq hg)
    · exact piece_handles rem hrem i k _ p1 q0 q1 z _ hz p q (by revert hpt; bv_decide) hp1 hq hg
  · exact piece_handles rem hrem i k p0 p1 q0 q1 z a hz p q hp0 hp1 hq hg

theorem stepBox_handles (rem : Nat) (hrem : rem ≤ 110) (k : T) (e : UInt32) (a : Acc) (i : In) (p q : UInt8)
    (hin : inBoxE e p q) (hg : Good (setLow k p q)) : Handles rem (stepBox (rampRow rem) rem k e a i) (setLow k p q) i := by
  obtain ⟨h0, h1, h2, h3⟩ := hin
  unfold stepBox
  dsimp only
  split
  · rename_i hz
    exact splitP_handles rem hrem i k _ _ _ _ _ true a hz.symm p q h0 h1 (fun h => by cases h) hg
  · rename_i hz
    simp only [Bool.not_eq_true] at hz
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      generalize fCut (pre i k) k.coll = th at hc1 hc2 ⊢
      have hth : th < 256 := by have := (b3 e).toNat_lt; omega
      have e1 : th.toUInt8.toNat = th := by simp; omega
      by_cases hqt : q.toNat < th
      · refine Handles.mono (splitP_le ..) (splitP_handles rem hrem i k _ _ _ _ _ false a hz.symm p q h0 h1 ?_ hg)
        intro _
        refine ⟨h2, ?_⟩
        rw [UInt8.le_iff_toNat_le, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]
        simp; omega
      · refine splitP_handles rem hrem i k _ _ _ _ _ false _ hz.symm p q h0 h1 ?_ hg
        intro _
        refine ⟨?_, h3⟩
        rw [UInt8.le_iff_toNat_le, e1]; omega
    · exact splitP_handles rem hrem i k _ _ _ _ _ false a hz.symm p q h0 h1 (fun _ => ⟨h2, h3⟩) hg

theorem foldl_prop {α : Type} (f : Acc → α → Acc) (hf : ∀ a y, AccLe a (f a y)) (P : Acc → Prop)
    (hP : ∀ a b, AccLe a b → P a → P b) (y : α) (hfy : ∀ a, P (f a y)) :
    ∀ (l : List α), y ∈ l → ∀ a : Acc, P (l.foldl f a) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons z l ih =>
    intro hy a
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hP _ _ (foldl_le f hf l _) (hfy a)
    · exact ih hy _

theorem Handles.congr {rem : Nat} {b : Acc} {t : T} {x j : In} (h : tStep bonusMap x t = tStep bonusMap j t)
    (hj : Handles rem b t j) : Handles rem b t x := by
  unfold Handles at *; rw [h]; exact hj

theorem stepAll_handles (rem : Nat) (hrem : rem ≤ 110) (k : T) (e : UInt32) (a : Acc) (p q : UInt8)
    (hin : inBoxE e p q) (hg : Good (setLow k p q)) (x : In) :
    Handles rem (stepAll (rampRow rem) rem a k e) (setLow k p q) x := by
  unfold stepAll
  rw [← Array.foldl_toList]
  have key : ∀ (L : Array In) (j : In), j ∈ L → tStep bonusMap x (setLow k p q) = tStep bonusMap j (setLow k p q) →
      Handles rem (L.toList.foldl (stepBox (rampRow rem) rem k e) a) (setLow k p q) x := by
    intro L j hj heq
    refine Handles.congr heq ?_
    exact foldl_prop (stepBox (rampRow rem) rem k e) (fun a i => stepBox_le _ _ k e a i) (fun b => Handles rem b (setLow k p q) j)
      (fun _ _ h1 h2 => Handles.mono h1 h2) j (fun a => stepBox_handles rem hrem k e a j p q hin hg)
      L.toList (Array.mem_toList_iff.mpr hj) a
  split
  · obtain ⟨j, hj, heq⟩ := gIn_cover x
    exact key gIn j hj (heq _ _)
  · rename_i hst
    have hst' : (setLow k p q).s.st ≠ 0 := by
      rw [setLow_st]; simpa using hst
    exact key aIn (airIn x) (airIn_mem x) (tStep_air _ x hst')

/-! ## The layer -/

theorem setLow_key (t : T) : setLow (keyOf t) t.pos.toUInt8 t.s.f = t := by
  unfold keyOf; rw [setLow_setLow, setLow_self]

theorem nextChunk_handles (rem : Nat) (hrem : rem ≤ 110) (nt c : Nat) (arr : Array (T × UInt32)) (t : T) (e : UInt32)
    (hmem : (keyOf t, e) ∈ arr) (hc : (hash (keyOf t)).toNat % nt = c) (hin : inBoxE e t.pos.toUInt8 t.s.f) (hg : Good t)
    (x : In) : Handles rem (nextChunk (rampRow rem) rem nt c arr) t x := by
  unfold nextChunk
  rw [← Array.foldl_toList]
  have hg' : Good (setLow (keyOf t) t.pos.toUInt8 t.s.f) := by rw [setLow_key]; exact hg
  have := foldl_prop (fun a ke => if (hash ke.1).toNat % nt == c then stepAll (rampRow rem) rem a ke.1 ke.2 else a)
    (fun a ke => by split; exact stepAll_le ..; exact AccLe.refl _)
    (fun b => Handles rem b (setLow (keyOf t) t.pos.toUInt8 t.s.f) x) (fun _ _ h1 h2 => Handles.mono h1 h2)
    (keyOf t, e) (fun a => by
      dsimp only
      rw [show ((hash (keyOf t)).toNat % nt == c) = true by simp [hc]]; simp only [↓reduceIte]
      exact stepAll_handles rem hrem (keyOf t) e a _ _ hin hg' x)
    arr.toList (Array.mem_toList_iff.mpr hmem) ⟨{}, false⟩
  rw [setLow_key] at this
  exact this

theorem mergeInto_eq (g h : Layer) : mergeInto g h = g.toList.foldl (fun acc kv => addEntry acc kv.1 kv.2) h := by
  unfold mergeInto; rw [Std.HashMap.fold_eq_foldl_toList]

theorem foldl_entries_mono (L : List (T × UInt32)) : ∀ h t, Covers h t → Covers (L.foldl (fun acc kv => addEntry acc kv.1 kv.2) h) t := by
  induction L with
  | nil => intro h t hc; exact hc
  | cons kv L ih => intro h t hc; exact ih _ _ (addEntry_mono _ _ _ _ hc)

theorem mergeInto_mono (g h : Layer) (t : T) (hc : Covers h t) : Covers (mergeInto g h) t := by
  rw [mergeInto_eq]; exact foldl_entries_mono _ _ _ hc

theorem mergeInto_left (g h : Layer) (t : T) (hc : Covers g t) : Covers (mergeInto g h) t := by
  obtain ⟨e, he, hb⟩ := hc
  have hmem : (keyOf t, e) ∈ g.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
  rw [mergeInto_eq]
  generalize g.toList = L at hmem
  induction L generalizing h with
  | nil => cases hmem
  | cons kv L ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact foldl_entries_mono _ _ _ (addEntry_new _ _ _ _ rfl hb)
    · exact ih _ hm

theorem mergeAcc_left (a b : Acc) : AccLe a (mergeAcc a b) :=
  ⟨fun h => by simp [mergeAcc, h], fun t h => mergeInto_mono _ _ _ h⟩
theorem mergeAcc_right (a b : Acc) : AccLe b (mergeAcc a b) :=
  ⟨fun h => by simp [mergeAcc, h], fun t h => mergeInto_left _ _ _ h⟩

theorem foldl_merge_ge (L : List Acc) : ∀ a, ∀ b ∈ L, AccLe b (L.foldl mergeAcc a) := by
  induction L with
  | nil => intro a b h; cases h
  | cons c L ih =>
    intro a b hb
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact AccLe.trans (mergeAcc_right _ _) (foldl_le mergeAcc (fun a y => mergeAcc_left a y) L _)
    · exact ih _ _ hb

/-- **One layer**: every state a layer stands for moves, under every input, into the next layer or a dead state, and
fires nothing. -/
theorem nextPar_handles (nt : Nat) (hnt : 0 < nt) (rem : Nat) (hrem : rem ≤ 110) (l : Layer) (t : T)
    (hc : Covers l t) (hg : Good t) (x : In) : Handles rem (nextPar nt rem l) t x := by
  obtain ⟨e, he, hin⟩ := hc
  have hmem : (keyOf t, e) ∈ l.toArray := Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr he
  unfold nextPar
  dsimp only
  have htasks : ((List.range nt).map fun c => Task.spawn fun _ => nextChunk (rampRow rem) rem nt c l.toArray).map Task.get =
      (List.range nt).map fun c => nextChunk (rampRow rem) rem nt c l.toArray := by
    rw [List.map_map]; rfl
  rw [htasks]
  have hcm : (hash (keyOf t)).toNat % nt ∈ List.range nt := List.mem_range.mpr (Nat.mod_lt _ hnt)
  refine Handles.mono (foldl_merge_ge _ _ _ (List.mem_map_of_mem hcm)) ?_
  exact nextChunk_handles rem hrem nt _ l.toArray t e hmem rfl hin hg x

/-! ## The search -/

/-- **The search's verdict**: if it finishes without a side pipe, no state its first layer stands for can fire the
side pipe in the frames it covered. -/
theorem runFrom_sound (nt : Nat) (hnt : 0 < nt) (fuel : Nat) : ∀ f l, runFrom nt fuel f l = true → f + fuel = T0 →
    ∀ t, Good t → Covers l t → ¬ CanFire fuel t := by
  induction fuel with
  | zero => intro f l _ _ t _ _ h; exact h
  | succ n ih =>
    intro f l hr hf t hg hc hcf
    simp only [runFrom, Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨hbad, hrest⟩ := hr
    have hrem : T0 - f - 1 = n := by omega
    rw [hrem] at hbad hrest
    obtain ⟨x, hx⟩ := hcf
    have hh := nextPar_handles nt hnt n (by unfold T0 at hf; omega) l t hc hg x hbad
    rcases hx with hx | ⟨hx0, hx⟩
    · exact hh.1 hx
    · rcases hh.2 hx0 with hcov | hdead
      · exact ih (f + 1) _ hrest (by omega) _ (good_step x t hg hx0) hcov hx
      · exact hdead hx

theorem good_start : Good bonusStart := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  unfold VelInv; decide

theorem start_covers : Covers start bonusStart := by
  refine ⟨pk 0 0 0 0, ?_, ?_⟩
  · unfold start; rw [Std.HashMap.getElem?_insert_self]
  · unfold inBoxE
    obtain ⟨c0, c1, c2, c3⟩ := b_pk 0 0 0 0
    rw [c0, c1, c2, c3]
    decide

/-! ## Runs with pauses -/

/-- Reached from the entry in `n` frames that moved, none firing an event. -/
inductive Reach : Nat → T → Prop
  | start : Reach 0 bonusStart
  | step {n : Nat} {t : T} (x : In) : Reach n t → (tStep bonusMap x t).evt = 0 → Reach (n + 1) (tStep bonusMap x t)

theorem canFire_succ (n : Nat) : ∀ t, CanFire n t → CanFire (n + 1) t := by
  induction n with
  | zero => intro t h; exact h.elim
  | succ n ih =>
    intro t ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rcases hx with hx | ⟨h0, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨h0, ih _ hx⟩

theorem canFire_le {n m : Nat} (h : n ≤ m) (t : T) (hc : CanFire n t) : CanFire m t := by
  induction h with
  | refl => exact hc
  | step _ ih => exact canFire_succ _ _ ih

theorem reach_fire {s : Nat} {t : T} (hr : Reach s t) : ∀ j, CanFire j t → CanFire (s + j) bonusStart := by
  induction hr with
  | start => intro j h; simpa using h
  | @step n' t' x _ he ih =>
    intro j h
    have := ih (j + 1) ⟨x, Or.inr ⟨he, h⟩⟩
    rwa [show n' + (j + 1) = n' + 1 + j by omega] at this

/-- **`ModelBound` from the search's verdict.** -/
theorem modelBound_of (h : ¬ CanFire 110 bonusStart) : ModelBound := by
  intro g k h0 hs hk x hx
  have hreach : ∀ m, m ≤ k → ∃ s, s ≤ m ∧ Reach s (g m) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, Nat.le_refl _, h0 ▸ Reach.start⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hs', hr⟩ := ih (by omega)
      rcases hs m (by omega) with he | ⟨x', hx', he⟩
      · exact ⟨s, by omega, he ▸ hr⟩
      · exact ⟨s + 1, by omega, hx' ▸ Reach.step x' hr (hx' ▸ he)⟩
  obtain ⟨s, hsk, hr⟩ := hreach k (Nat.le_refl _)
  exact h (canFire_le (by omega) _ (reach_fire hr 1 ⟨x, Or.inl hx⟩))

end Smb.Goal.BonusDP

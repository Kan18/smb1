import Smb.Bound.BonusFaithDPBounds

/-!
# What the masked range search shows

A layer of `BonusFaithDP` stands for a state `t` with live buffer `B` (`CoversM`) when `t` is in a box of its key and
the box's mask holds every row-7 coin of `B` (`Sup`). `runFromM_sound`: if the search finishes, no state its first
layer stands for can fire the side pipe in the frames it covered, through faithful frames on room buffers and stills
(`FCanFire`). `faith_bound`: from the entry, on any room buffer, within 110 ticks.

The step (`pieceM_handles`): the faithful frame either has no row-7 coin at the head (`HeadNot7`), and is the model's
(`BonusBG.tStepF_room`), with the tracked foot or side coin gone (`sup_cUpd`); or the head is at one, which the mask then holds
(`headBad`), and the frame is the model's or the coin's early return (`stepF_head`), which the search adds with the
coin gone.
-/

namespace Smb.Goal.BonusFaithDP
open Smb Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusDP
open Smb.Routine.BonusBG (tStepF collideF coreF HeadNot7 RoomGeom tStepF_room)
open Smb.Routine.BonusBufSub (Bounce HeadOk preT)
open Smb.Routine.BonusMapKeep (CoinSub)

/-! ## Masks -/

theorem bit_clr (c k j : UInt8) (hk : k < 7) (hj : j < 7) (hne : k ≠ j) (h : ((c >>> k) &&& 1) = 1) :
    (((c &&& ~~~((1 : UInt8) <<< j)) >>> k) &&& 1) = 1 := by
  revert hk hj hne h; bv_decide

theorem bit_or (c d k : UInt8) (h : ((c >>> k) &&& 1) = 1) : (((c ||| d) >>> k) &&& 1) = 1 := by
  revert h; bv_decide

theorem bit_or' (c d k : UInt8) (h : ((d >>> k) &&& 1) = 1) : (((c ||| d) >>> k) &&& 1) = 1 := by
  revert h; bv_decide

theorem toU8 (n : Nat) (h : n < 256) : n.toUInt8.toNat = n := by simp; omega

theorem has_range {c : UInt8} {col : Nat} (h : has c col = true) : 4 ≤ col ∧ col ≤ 10 := by
  unfold has at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩

theorem has_or_l (c d : UInt8) (col : Nat) (h : has c col = true) : has (c ||| d) col = true := by
  unfold has at *; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  exact ⟨h.1, bit_or _ _ _ h.2⟩

theorem has_or_r (c d : UInt8) (col : Nat) (h : has d col = true) : has (c ||| d) col = true := by
  unfold has at *; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  exact ⟨h.1, bit_or' _ _ _ h.2⟩

theorem has_clr (c : UInt8) (col L : Nat) (hL : 4 ≤ L ∧ L ≤ 10) (hne : col ≠ L) (h : has c col = true) :
    has (clr c L) col = true := by
  unfold has clr at *; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  refine ⟨h.1, bit_clr _ _ _ ?_ ?_ ?_ h.2⟩
  · rw [UInt8.lt_iff_toNat_lt, toU8 _ (by omega)]; simp; omega
  · rw [UInt8.lt_iff_toNat_lt, toU8 _ (by omega)]; simp; omega
  · intro e; have := congrArg UInt8.toNat e; rw [toU8 _ (by omega), toU8 _ (by omega)] at this; omega

theorem has_7F (col : Nat) (h1 : 4 ≤ col) (h2 : col ≤ 10) : has 0x7F col = true := by
  have : col = 4 ∨ col = 5 ∨ col = 6 ∨ col = 7 ∨ col = 8 ∨ col = 9 ∨ col = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The mask holds every row-7 coin of the buffer. -/
def Sup (c : UInt8) (B : Map) : Prop := ∀ col, coinT (B.tile col 7) = true → has c col = true

theorem Sup.mono {c : UInt8} {B B' : Map} (h : Sup c B) (hm : CoinMono B' B) : Sup c B' := fun col hc => h col (hm col hc)
theorem Sup.or_l {c : UInt8} {B : Map} (h : Sup c B) (d : UInt8) : Sup (c ||| d) B := fun col hc => has_or_l _ _ _ (h col hc)
theorem Sup.or_r {d : UInt8} {B : Map} (h : Sup d B) (c : UInt8) : Sup (c ||| d) B := fun col hc => has_or_r _ _ _ (h col hc)

/-! ## The room's cells -/

theorem tileAt_eqM (m : Map) (t : T) (x a : Nat) :
    tileAt m t x a = if rowN t.s.y a ≥ 0xD0 then 0 else m.tile ((t.pixel + x) / 16) (rowN t.s.y a / 16) := rfl

theorem tileAt_row {m : Map} {t : T} {x a : Nat} (h : rowN t.s.y a < 0xD0) :
    tileAt m t x a = m.tile ((t.pixel + x) / 16) (rowN t.s.y a / 16) := by
  rw [tileAt_eqM]; simp only [show ¬ (rowN t.s.y a ≥ 0xD0) by omega, ↓reduceIte]

/-- A cell that is air or a coin in the room is air or a coin in its buffers. -/
theorem RoomBuf.zc {B : Map} (hB : RoomBuf B) (c r : Nat) (hr : r < 13)
    (h : bonusMap.tile c r = 0 ∨ coinT (bonusMap.tile c r) = true) : B.tile c r = 0 ∨ coinT (B.tile c r) = true := by
  obtain ⟨m'', hb, hcs⟩ := hB
  rcases hb c r hr with e | ⟨e52, e23⟩
  · rw [e]
    rcases hcs c r hr with e' | ⟨-, e'⟩
    · rw [e']; exact h
    · exact Or.inl e'
  · rcases hcs c r hr with e' | ⟨-, e'⟩
    · rw [e52] at e'; rw [← e'] at h; exact absurd h (by decide)
    · rw [e52] at e'; exact absurd e' (by decide)

set_option maxRecDepth 100000 in
theorem feet_head' : ∀ n, n < 256 → (((n + 0x20) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF < 0xD0 →
    ((((n + 0x20) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 7 →
    (((n + 0x12) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF < 0xD0 ∧
      (((((n + 0x12) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 6 ∨
        ((((n + 0x12) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 7) := by
  decide

/-- Feet in row 7: the head in row 6 or 7. -/
theorem feet_head (y : UInt8) (h1 : rowN y 0x20 < 0xD0) (h2 : rowN y 0x20 / 16 = 7) :
    rowN y 0x12 < 0xD0 ∧ (rowN y 0x12 / 16 = 6 ∨ rowN y 0x12 / 16 = 7) :=
  feet_head' y.toNat y.toNat_lt h1 h2

/-! ## The head -/

theorem headBad_of {c : UInt8} {B : Map} (hs : Sup c B) (p : T) (hy : p.s.y ≥ 0x10)
    (hc : coinT (tileAt B p 8 0x12) = true) (h7 : rowN p.s.y 0x12 / 16 = 7) : headBad c p = true := by
  rw [tileAt_eqM] at hc
  split at hc
  · exact absurd hc (by decide)
  · rename_i hr
    rw [h7] at hc
    have hcol := hs _ hc
    simp only [headBad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨hy, by omega⟩, h7⟩, hcol⟩

theorem headNot7_of {c : UInt8} {B : Map} (hs : Sup c B) (p : T) (h : headBad c p = false) : HeadNot7 B p := by
  intro hy hc h7
  have := headBad_of hs p hy hc h7
  rw [h] at this; cases this

theorem c1_fields (p : T) : (c1 p).yh = p.yh ∧ (c1 p).s.y = p.s.y ∧ (c1 p).pos = p.pos := by
  unfold c1; split <;> exact ⟨rfl, rfl, rfl⟩

theorem cUpd_guard (c : UInt8) (p : T) (h : (p.yh != 1 || p.s.y ≥ 0xCF) = true) : cUpd c p = c := by
  unfold cUpd; simp only [h, ↓reduceIte]

/-- **A frame with a coin at the head in row 7**: the model's frame (the collision stops before the head), or the
coin's early return, which takes it. -/
theorem stepF_head {B : Map} {x : In} {t : T} (_hr : RoomStep B x t) (h7 : ¬ HeadNot7 B (preM x t)) :
    (tStepF B x t = tStep bonusMap x t ∧ ((preM x t).yh != 1 || (preM x t).s.y ≥ 0xCF) = true) ∨
    (tStepF B x t = cColl (c1 (preM x t)) ∧ takeCell B (preM x t) = some (((preM x t).pixel + 8) / 16, 7)) := by
  unfold HeadNot7 at h7
  simp only [Classical.not_imp, Decidable.not_not] at h7
  obtain ⟨hy, hc, hrow⟩ := h7
  have e1 : tStepF B x t = collideF B x.down (preM x t) := by unfold tStepF; rw [preT_eq]
  have e2 : tStep bonusMap x t = collide bonusMap x.down (preM x t) := by
    rw [Smb.Routine.BonusBufSub.tStep_pre, preT_eq]
  rw [e1, e2, collideF_split, collide_eq]
  generalize preM x t = p at hy hc hrow ⊢
  obtain ⟨f1, f2, f3⟩ := c1_fields p
  by_cases g1 : ((c1 p).yh != 1) = true
  · left; simp only [g1, ↓reduceIte, true_and]; rw [f1] at g1; simp [g1]
  simp only [g1, ↓reduceIte, Bool.false_eq_true]
  by_cases g2 : (cColl (c1 p)).s.y ≥ 0xCF
  · left; simp only [g2, ↓reduceIte, true_and]
    have : p.s.y ≥ 0xCF := by rw [← f2]; exact g2
    simp [this]
  simp only [g2, ↓reduceIte]
  right
  have hy' : (cColl (c1 p)).s.y = p.s.y := f2
  have hp' : (cColl (c1 p)).pos = p.pos := f3
  have ht : tileAt B (cColl (c1 p)) 8 0x12 = tileAt B p 8 0x12 := by unfold tileAt T.pixel; rw [hy', hp']
  rw [coreF_split]
  have hh : ((cColl (c1 p)).s.y ≥ 0x10 && coinT (tileAt B (cColl (c1 p)) 8 0x12)) = true := by
    rw [ht, hy']; simp [hy, hc]
  simp only [hh, ↓reduceIte, true_and]
  have g1' : (p.yh != 1 || p.s.y ≥ 0xCF) = false := by
    rw [f1] at g1; rw [hy'] at g2; simp only [Bool.not_eq_true] at g1; simp [g1, g2]
  unfold takeCell
  simp only [g1', Bool.false_eq_true, ↓reduceIte]
  have hh' : (p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12)) = true := by simp [hy, hc]
  simp only [hh', ↓reduceIte]
  show some ((p.pixel + 8) / 16, rowN p.s.y 0x12 / 16) = some ((p.pixel + 8) / 16, 7)
  rw [show rowN p.s.y 0x12 / 16 = 7 from hrow]

/-! ## The feet -/

/-- **The foot's coin**: with no row-7 coin at the head, the mask without the foot check's row-7 coin holds the next
buffer's. -/
theorem sup_cUpd {c : UInt8} {B B' : Map} {p : T} (hB : RoomBuf B) (hs : Sup c B) (h7 : HeadNot7 B p)
    (hm : CoinMono B' B) (hg : CoinGone B p B') : Sup (cUpd c p) B' := by
  intro col hcol
  have hcB := hm col hcol
  have hc := hs col hcB
  have hgone : takeCell B p ≠ some (col, 7) := by
    intro e; have := hg col e; rw [hcol] at this; cases this
  unfold cUpd
  split
  · exact hc
  rename_i g1
  split
  · split
    · rename_i hrise
      have hr := hrise
      simp only [sideWindow, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨hy0, hy1⟩, _⟩, _⟩, _⟩ := hr
      have rows : rowN p.s.y 0x12 / 16 = 7 ∧ rowN p.s.y 0x20 = 128 ∧ rowN p.s.y 0x18 = 112 := by
        change 128 ≤ p.s.y.toNat at hy0
        change p.s.y.toNat ≤ 135 at hy1
        unfold rowN
        generalize p.s.y.toNat = n at *
        have : n = 128 ∨ n = 129 ∨ n = 130 ∨ n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 := by omega
        rcases this with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
      have hn : (p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12)) = false := by
        cases hh : (p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12))
        · rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact False.elim (h7 hh.1 hh.2 rows.1)
      have hf (x : Nat) : coinT (tileAt B p x 0x20) = false := by
        rw [tileAt_eqM, rows.2.1]
        change coinT (B.tile _ 8) = false
        cases e : coinT (B.tile ((p.pixel + x) / 16) 8)
        · rfl
        have := (hB.geom.1 _ _ (by decide) e).2.2
        omega
      have ht (x : Nat) : tileAt B p x 0x18 = B.tile ((p.pixel + x) / 16) 7 := by
        rw [tileAt_eqM, rows.2.2]; rfl
      simp only [takeCell, g1, hn, hf, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hrise, ht] at hgone
      unfold probeUpd
      split
      · rename_i hl
        by_cases e : col = (p.pixel + 2) / 16
        · subst col; simp [hcB] at hgone
        · exact has_clr _ _ _ (has_range hl) e hc
      · rename_i hl
        split
        · rename_i cond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at cond
          by_cases e : col = (p.pixel + 13) / 16
          · subst col
            rcases hB.zc _ 7 (by decide) cond.1 with hz | hcoin
            · simp [hz, hcB, show coinT 0 = false by decide] at hgone
            · exact False.elim (hl (hs _ hcoin))
          · exact has_clr _ _ _ (has_range cond.2) e hc
        · exact hc
    · exact hc
  rename_i g2
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Nat.not_le] at g2
  obtain ⟨g2a, g2b⟩ := g2
  obtain ⟨hr12, hrow12⟩ := feet_head p.s.y g2a g2b
  have hnohead : (p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12)) = false := by
    cases hh : (p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12))
    · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exfalso
    rcases hrow12 with h6 | h7'
    · rw [tileAt_row hr12, h6] at hh
      have := hB.geom.1 _ 6 (by decide) hh.2
      omega
    · exact h7 hh.1 hh.2 h7'
  have hL : tileAt B p 3 0x20 = B.tile ((p.pixel + 3) / 16) 7 := by rw [tileAt_row g2a, g2b]
  have hR : tileAt B p 0x0C 0x20 = B.tile ((p.pixel + 0x0C) / 16) 7 := by rw [tileAt_row g2a, g2b]
  dsimp only
  split
  · rename_i hhL
    by_cases e : col = (p.pixel + 3) / 16
    · exfalso; apply hgone
      unfold takeCell
      simp only [g1, Bool.false_eq_true, ↓reduceIte, hnohead]
      rw [hL, ← e, hcB]; simp only [↓reduceIte, g2b]
    · exact has_clr _ _ _ (has_range hhL) e hc
  · rename_i hhL
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hzc, hhR⟩ := hcond
      by_cases e : col = (p.pixel + 0x0C) / 16
      · exfalso; apply hgone
        have hLnc : coinT (B.tile ((p.pixel + 3) / 16) 7) = false := by
          cases h' : coinT (B.tile ((p.pixel + 3) / 16) 7)
          · rfl
          · exact absurd (hs _ h') hhL
        have hL0 : B.tile ((p.pixel + 3) / 16) 7 = 0 := by
          rcases hB.zc _ 7 (by decide) hzc with h0 | h0
          · exact h0
          · rw [h0] at hLnc; cases hLnc
        unfold takeCell
        simp only [g1, Bool.false_eq_true, ↓reduceIte, hnohead]
        rw [hL, hR, hLnc, hL0, ← e, hcB]
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, g2b]
      · exact has_clr _ _ _ (has_range hhR) e hc
    · exact hc

/-! ## Boxes with masks -/

theorem pkM_box (e : UInt32) (c : UInt8) : boxOf (pkM e c) = e := by unfold boxOf pkM; bv_decide
theorem pkM_mask (e : UInt32) (c : UInt8) : maskOf (pkM e c) = c := by unfold maskOf pkM; bv_decide
theorem hullM_box (e n : UInt64) : boxOf (hullM e n) = hull (boxOf e) (boxOf n) := by unfold hullM; rw [pkM_box]
theorem hullM_mask (e n : UInt64) : maskOf (hullM e n) = maskOf e ||| maskOf n := by unfold hullM; rw [pkM_mask]

/-- A layer stands for `t` with buffer `B`. -/
def CoversM (h : LayerM) (t : T) (B : Map) : Prop :=
  ∃ v, h[keyOf t]? = some v ∧ inBoxE (boxOf v) t.pos.toUInt8 t.s.f ∧ Sup (maskOf v) B

theorem CoversM.mono {h : LayerM} {t : T} {B B' : Map} (hc : CoversM h t B) (hm : CoinMono B' B) : CoversM h t B' := by
  obtain ⟨v, h1, h2, h3⟩ := hc; exact ⟨v, h1, h2, h3.mono hm⟩

theorem addEntryM_mono (h : LayerM) (k : T) (n : UInt64) (t : T) (B : Map) (hc : CoversM h t B) :
    CoversM (addEntryM h k n) t B := by
  obtain ⟨e, he, hb, hs⟩ := hc
  unfold addEntryM CoversM
  rw [Std.HashMap.getElem?_insert]
  by_cases hk : k = keyOf t
  · subst hk; simp only [beq_self_eq_true, ↓reduceIte, he, Option.some.injEq, exists_eq_left']
    rw [hullM_box, hullM_mask]
    exact ⟨inBox_hull_l _ _ _ _ hb, hs.or_l _⟩
  · have : (k == keyOf t) = false := by simpa using hk
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ⟨e, he, hb, hs⟩

theorem addEntryM_new (h : LayerM) (k : T) (n : UInt64) (t : T) (B : Map) (hk : keyOf t = k)
    (hb : inBoxE (boxOf n) t.pos.toUInt8 t.s.f) (hs : Sup (maskOf n) B) : CoversM (addEntryM h k n) t B := by
  subst hk
  unfold addEntryM CoversM
  rw [Std.HashMap.getElem?_insert]
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
  split
  · exact ⟨hb, hs⟩
  · rw [hullM_box, hullM_mask]; exact ⟨inBox_hull_r _ _ _ _ hb, hs.or_r _⟩

/-! ## The search only grows -/

def AccLeM (a b : AccM) : Prop := (a.bad = true → b.bad = true) ∧ ∀ t B, CoversM a.h t B → CoversM b.h t B

theorem AccLeM.refl (a : AccM) : AccLeM a a := ⟨id, fun _ _ => id⟩
theorem AccLeM.trans {a b c : AccM} (h1 : AccLeM a b) (h2 : AccLeM b c) : AccLeM a c :=
  ⟨fun h => h2.1 (h1.1 h), fun t B h => h2.2 t B (h1.2 t B h)⟩

theorem addBoxM_le (rt : Array Nat) (rem : Nat) (a : AccM) (r : T) (c plo phi flo fhi : UInt8) :
    AccLeM a (addBoxM rt rem a r c plo phi flo fhi) := by
  obtain ⟨h, bad⟩ := a
  unfold addBoxM
  dsimp only
  split
  · exact ⟨fun hb => by simp only at hb; simp [hb], fun t B hc => hc⟩
  · split
    · exact AccLeM.refl _
    · exact ⟨id, fun t B hc => addEntryM_mono _ _ _ t B hc⟩

theorem pieceM_le (rt : Array Nat) (rem : Nat) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccLeM a (pieceM rt rem c i k p0 p1 q0 q1 z a) := by
  unfold pieceM
  dsimp only
  split
  · exact ⟨fun _ => rfl, fun _ _ h => h⟩
  · split
    · exact AccLeM.trans (addBoxM_le ..) (addBoxM_le ..)
    · exact addBoxM_le ..

theorem splitPM_le (rt : Array Nat) (rem : Nat) (c : UInt8) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccLeM a (splitPM rt rem c i k v p0 p1 q0 q1 z a) := by
  unfold splitPM
  dsimp only
  split
  · exact AccLeM.trans (pieceM_le ..) (pieceM_le ..)
  · exact pieceM_le ..

theorem stepBoxM_le (rt : Array Nat) (rem : Nat) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In) :
    AccLeM a (stepBoxM rt rem k e c a i) := by
  unfold stepBoxM
  dsimp only
  split
  · exact splitPM_le ..
  · split
    · exact AccLeM.trans (splitPM_le ..) (splitPM_le ..)
    · exact splitPM_le ..

theorem foldl_leM {α : Type} (f : AccM → α → AccM) (hf : ∀ a x, AccLeM a (f a x)) (l : List α) (a : AccM) :
    AccLeM a (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact AccLeM.refl _
  | cons x l ih => exact AccLeM.trans (hf a x) (ih _)

theorem stepAllM_le (rt : Array Nat) (rem : Nat) (a : AccM) (k : T) (v : UInt64) : AccLeM a (stepAllM rt rem a k v) := by
  unfold stepAllM
  rw [← Array.foldl_toList]
  exact foldl_leM _ (fun a i => stepBoxM_le rt rem k _ _ a i) _ _

/-! ## Good states -/

/-- `BonusDP.good_step` for any collision that only pushes. -/
theorem goodG (x : In) (t r : T) (hr : Push (preM x t) r) (hg : Good t) (he : r.evt = 0) : Good r := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have hpv : PV (midOf x t).pos (midOf x t).s.v r.pos r.s.v := by have := hr.1; rwa [preM_pos, preM_v] at this
  refine ⟨he, ?_, ?_, ?_⟩
  · have hs := s3_step x t g2
    have hv3 : (midOf x t).s.v = (s3Of (pre x t) t.coll).v := by rw [midOf_mk]
    rcases hpv with ⟨_, hv⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv]
    · rw [hv3]; exact hs.1
    · decide
    · decide
  · obtain ⟨m1, -, -, -, m5⟩ := midOf_vert x t g3
    have f1 := tFall_velinv _ m1 m5
    unfold preM at hr
    obtain ⟨-, v1, v2, v3, v4, v5, v6⟩ := hr
    unfold VelInv at *
    rw [setPrevA_g] at v4; rw [setPrevA_gfall] at v5; rw [setPrevA_vy, setPrevA_vf] at v6
    rcases v6 with ⟨w1, w2⟩ | w | w
    · rw [w1, w2, v4, v5]; exact f1
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inr w)
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inl w)
  · rcases hpv with ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp]
    · rw [midOf_pos_eq]; exact movePos_lt _ _
    · exact lt24_mask _
    · exact lt24_mask _

theorem early_push (p : T) : Push p (cColl (c1 p)) := keep_push (keep_trans (c1_keep p) (cColl_keep _)) (push_refl _)

/-! ## Each piece lands in the next layer -/

/-- After `b`, a faithful frame `x` from `t` on a room buffer the mask `c` holds is accounted for: it fires nothing,
and with the next buffer it lands in `b` or in a state that can't fire. -/
def HandlesM (rem : Nat) (b : AccM) (t : T) (c : UInt8) (x : In) : Prop :=
  b.bad = false → ∀ B, RoomStep B x t → Sup c B → (tStepF B x t).evt ≠ 1 ∧
    ((tStepF B x t).evt = 0 → ∀ B', CoinMono B' B → CoinGone B (preT x t) B' →
      CoversM b.h (tStepF B x t) B' ∨ ¬ FCanFire rem (tStepF B x t) B')

theorem HandlesM.mono {rem : Nat} {a b : AccM} {t : T} {c : UInt8} {x : In} (hab : AccLeM a b)
    (h : HandlesM rem a t c x) : HandlesM rem b t c x := by
  intro hb B hrs hs
  have ha : a.bad = false := by
    cases h' : a.bad
    · rfl
    · rw [hab.1 h'] at hb; cases hb
  obtain ⟨h1, h2⟩ := h ha B hrs hs
  exact ⟨h1, fun h0 B' hm hg => (h2 h0 B' hm hg).imp (hab.2 _ _) id⟩

theorem addBoxM_spec (rem : Nat) (hrem : rem ≤ 110) (a : AccM) (r0 : T) (c plo phi flo fhi : UInt8) (t' : T)
    (hk : keyOf t' = keyOf r0) (he : t'.evt = r0.evt) (hin : inBoxE (pk plo phi flo fhi) t'.pos.toUInt8 t'.s.f)
    (hphi : t'.pos.toUInt8 ≤ phi) (hg : t'.evt = 0 → Good t')
    (hb : (addBoxM (rampRow rem) rem a r0 c plo phi flo fhi).bad = false) :
    t'.evt ≠ 1 ∧ (t'.evt = 0 → ∀ B', Sup c B' →
      CoversM (addBoxM (rampRow rem) rem a r0 c plo phi flo fhi).h t' B' ∨ ¬ FCanFire rem t' B') := by
  obtain ⟨h, bad⟩ := a
  unfold addBoxM at hb ⊢
  dsimp only at hb ⊢
  rw [he]
  by_cases h1 : (r0.evt != 0) = true
  · simp only [h1, ↓reduceIte] at hb ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
    simp only [bne_iff_ne, ne_eq] at h1
    exact ⟨hb.2, fun h0 => absurd h0 h1⟩
  · simp only [h1, ↓reduceIte, Bool.false_eq_true] at hb ⊢
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1
    refine ⟨by rw [h1]; decide, fun h0 B' hs => ?_⟩
    have hg' := hg (he.trans h0)
    by_cases h2 : (xPruned (rampRow rem) r0 phi || yPruned rem r0) = true
    · simp only [h2, ↓reduceIte]
      right
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact xPruned_deadF rem hrem r0 phi h2 t' hk hphi hg' B'
      · exact yPruned_deadF rem hrem r0 h2 t' hk hg' B'
    · simp only [h2, ↓reduceIte, Bool.false_eq_true]
      exact Or.inl (addEntryM_new _ _ _ _ _ hk (by rw [pkM_box]; exact hin) (by rw [pkM_mask]; exact hs))

theorem tStep_lo (m : Map) (i : In) (t : T) :
    (tStep m i t).pos.toUInt8 = (midOf i t).pos.toUInt8 ∧ (tStep m i t).s.f = (midOf i t).s.f := by
  rw [tStep_low m i t]; exact ⟨lowP_setLow _ _ _, lowF_setLow _ _ _⟩

theorem setPrevA_setLow (i : In) (t : T) (a b : UInt8) : setPrevA i (setLow t a b) = setLow (setPrevA i t) a b := rfl

theorem early_evt (P : T) : (cColl (c1 P)).evt = P.evt := by unfold cColl c1; split <;> rfl

theorem preM_evt (i : In) (t : T) : (preM i t).evt = t.evt := by
  unfold preM; rw [setPrevA_evt, tFall_evt, midOf_evt]

theorem preM_shift (i : In) (k : T) (p p0 p1 q q0 q1 qr : UInt8)
    (hp0 : p0 ≤ p) (hp1 : p ≤ p1)
    (hq : Zc i k.s = false → q0 ≤ q ∧ q ≤ q1 ∧ qr = q0)
    (hwp : (midOf i (setLow k p0 qr)).pos.toUInt8.toNat + (p1 - p0).toNat ≤ 255)
    (hwf : Zc i k.s = false → (midOf i (setLow k p0 qr)).s.f.toNat + (q1 - q0).toNat ≤ 255) :
    preM i (setLow k p q) =
      setLow (preM i (setLow k p0 qr)) ((midOf i (setLow k p0 qr)).pos.toUInt8 + (p - p0))
        (if Zc i k.s then (midOf i (setLow k p0 qr)).s.f else (midOf i (setLow k p0 qr)).s.f + (q - q0)) := by
  unfold preM
  rw [midOf_shift i k p p0 p1 q q0 q1 qr hp0 hp1 hq hwp hwf, tFall_setLow, setPrevA_setLow]

theorem headBad_setLow (c : UInt8) (t : T) (a b : UInt8) : headBad c (setLow t a b) = headBad c t := by
  unfold headBad; rw [pixel_setLow]; rfl

theorem cUpd_setLow (c : UInt8) (t : T) (a b : UInt8) : cUpd c (setLow t a b) = cUpd c t := by
  unfold cUpd; rw [pixel_setLow]; rfl

theorem pieceM_handles (rem : Nat) (hrem : rem ≤ 110) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) :
    HandlesM rem (pieceM (rampRow rem) rem c i k p0 p1 q0 q1 z a) (setLow k p q) c i := by
  intro hb B hrs hs
  unfold pieceM at hb ⊢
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
  have hq' : Zc i k.s = false → q0 ≤ q ∧ q ≤ q1 ∧ q0 = q0 := fun h => by rw [← hz] at h; exact ⟨(hq h).1, (hq h).2, rfl⟩
  have hsh := tStep_shift bonusMap i k p p0 p1 q q0 q1 q0 hp0 hp1 hq' hw1 hwf
  obtain ⟨lo1, lo2⟩ := tStep_lo bonusMap i (setLow k p0 q0)
  have hpsh := preM_shift i k p p0 p1 q q0 q1 q0 hp0 hp1 hq' (by rw [← lo1]; exact hw1)
    (fun h => by rw [← lo2]; exact hwf h)
  rw [← lo1, ← lo2] at hpsh
  rw [← hz] at hsh hpsh
  have hgood : ∀ r, Push (preM i (setLow k p q)) r → r.evt = 0 → Good r := fun r hr he => goodG i _ r hr hg he
  generalize tStep bonusMap i (setLow k p0 q0) = r0 at hb hw1 hw2 hsh hpsh ⊢
  generalize preM i (setLow k p0 q0) = pr0 at hb hpsh ⊢
  -- the box the frame's pieces land in
  obtain ⟨c0, c1', c2, c3⟩ := b_pk r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f (if z then r0.s.f else r0.s.f + (q1 - q0))
  have sp := shift_in r0.pos.toUInt8 p p0 p1 hp0 hp1 hw1
  have hbox : ∀ X : T, inBoxE (pk r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
      (if z then r0.s.f else r0.s.f + (q1 - q0)))
      (setLow X (r0.pos.toUInt8 + (p - p0)) (if z then r0.s.f else r0.s.f + (q - q0))).pos.toUInt8
      (setLow X (r0.pos.toUInt8 + (p - p0)) (if z then r0.s.f else r0.s.f + (q - q0))).s.f := by
    intro X
    unfold inBoxE
    rw [c0, c1', c2, c3, lowP_setLow, lowF_setLow]
    refine ⟨sp.1, sp.2, ?_⟩
    cases z
    · obtain ⟨hq1, hq2⟩ := hq rfl
      have sq' := shift_in r0.s.f q q0 q1 hq1 hq2 (hw2 rfl)
      exact ⟨sq'.1, sq'.2⟩
    · exact ⟨UInt8.le_refl _, UInt8.le_refl _⟩
  have hphi : ∀ X : T, (setLow X (r0.pos.toUInt8 + (p - p0)) (if z then r0.s.f else r0.s.f + (q - q0))).pos.toUInt8 ≤
      r0.pos.toUInt8 + (p1 - p0) := fun X => by rw [lowP_setLow]; exact sp.2
  generalize r0.pos.toUInt8 + (p - p0) = A at hbox hphi hsh hpsh
  generalize (if z then r0.s.f else r0.s.f + (q - q0)) = F at hbox hphi hsh hpsh
  have hB := hrs.buf
  have hpre : preM i (setLow k p q) = setLow pr0 A F := hpsh
  have hhb : headBad c (preM i (setLow k p q)) = headBad c pr0 := by rw [hpre, headBad_setLow]
  have hcu : cUpd c (preM i (setLow k p q)) = cUpd c pr0 := by rw [hpre, cUpd_setLow]
  have hcol : ((preM i (setLow k p q)).pixel + 8) / 16 = (pr0.pixel + 8) / 16 := by rw [hpre, pixel_setLow]
  have hev0 : (setLow k p q).evt = 0 := hg.1
  have hevE : (cColl (c1 (preM i (setLow k p q)))).evt = 0 := by rw [early_evt, preM_evt]; exact hev0
  have hmodel : ∀ a1 : AccM, a1.bad = false →
      (tStep bonusMap i (setLow k p q)).evt ≠ 1 ∧ ((tStep bonusMap i (setLow k p q)).evt = 0 → ∀ B', Sup (cUpd c pr0) B' →
        CoversM (addBoxM (rampRow rem) rem a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).h (tStep bonusMap i (setLow k p q)) B' ∨
        ¬ FCanFire rem (tStep bonusMap i (setLow k p q)) B') ∨
      (addBoxM (rampRow rem) rem a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).bad = true := by
    intro a1 _
    cases hb1 : (addBoxM (rampRow rem) rem a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).bad
    · left
      exact addBoxM_spec rem hrem a1 r0 (cUpd c pr0) _ _ _ _ (tStep bonusMap i (setLow k p q))
        (by rw [hsh, keyOf_setLow]) (by rw [hsh]; rfl) (by rw [hsh]; exact hbox r0) (by rw [hsh]; exact hphi r0)
        (fun h0 => hgood _ (by rw [Smb.Routine.BonusBufSub.tStep_pre, preT_eq]; exact collide_push _ _ _) h0) hb1
    · right; rfl
  -- the frame is the model's, with the mask `cUpd`
  have model_case : ∀ b : AccM, AccLeM (addBoxM (rampRow rem) rem a r0 (cUpd c pr0) r0.pos.toUInt8
        (r0.pos.toUInt8 + (p1 - p0)) r0.s.f (if z then r0.s.f else r0.s.f + (q1 - q0))) b → b.bad = false →
      tStepF B i (setLow k p q) = tStep bonusMap i (setLow k p q) →
      (∀ B', CoinMono B' B → CoinGone B (preT i (setLow k p q)) B' → Sup (cUpd c pr0) B') →
      (tStepF B i (setLow k p q)).evt ≠ 1 ∧ ((tStepF B i (setLow k p q)).evt = 0 → ∀ B', CoinMono B' B →
        CoinGone B (preT i (setLow k p q)) B' →
        CoversM b.h (tStepF B i (setLow k p q)) B' ∨ ¬ FCanFire rem (tStepF B i (setLow k p q)) B') := by
    intro b hle hbb heq hsup
    have hb1 : (addBoxM (rampRow rem) rem a r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
        (if z then r0.s.f else r0.s.f + (q1 - q0))).bad = false := by
      cases h' : (addBoxM (rampRow rem) rem a r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
        (if z then r0.s.f else r0.s.f + (q1 - q0))).bad
      · rfl
      · rw [hle.1 h'] at hbb; cases hbb
    have ha : a.bad = false := by
      cases h' : a.bad
      · rfl
      · rw [(addBoxM_le (rampRow rem) rem a r0 _ _ _ _ _).1 h'] at hb1; cases hb1
    rcases hmodel a ha with ⟨m1, m2⟩ | hbad
    · rw [heq]
      refine ⟨m1, fun h0 B' hm hgo => ?_⟩
      rcases m2 h0 B' (hsup B' hm hgo) with h | h
      · exact Or.inl (hle.2 _ _ h)
      · exact Or.inr h
    · rw [hbad] at hb1; cases hb1
  by_cases hbad : headBad c pr0 = true
  · -- the head may be at a row-7 coin: the model's frame or the early return
    simp only [hbad, ↓reduceIte] at hb ⊢
    have hle1 := addBoxM_le (rampRow rem) rem (addBoxM (rampRow rem) rem a r0 (cUpd c pr0) r0.pos.toUInt8
        (r0.pos.toUInt8 + (p1 - p0)) r0.s.f (if z then r0.s.f else r0.s.f + (q1 - q0))) (cColl (c1 pr0))
        (clr c ((pr0.pixel + 8) / 16)) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
        (if z then r0.s.f else r0.s.f + (q1 - q0))
    by_cases h7 : HeadNot7 B (preM i (setLow k p q))
    · obtain ⟨m'', hbn, hcs, hh⟩ := hrs
      exact model_case _ hle1 hb (tStepF_room hbn hcs i _ hh (by rw [preT_eq]; exact h7))
        (fun B' hm hgo => by rw [← hcu]; exact sup_cUpd hB hs h7 hm (by rw [← preT_eq]; exact hgo))
    rcases stepF_head hrs h7 with ⟨heq, hguard⟩ | ⟨heq, htake⟩
    · exact model_case _ hle1 hb heq (fun B' hm _ => by rw [← hcu, cUpd_guard c _ hguard]; exact hs.mono hm)
    · -- the early return
      have hS : has c ((pr0.pixel + 8) / 16) = true := by
        rw [← hcol]
        unfold HeadNot7 at h7
        simp only [Classical.not_imp, Decidable.not_not] at h7
        have := headBad_of hs _ h7.1 h7.2.1 h7.2.2
        simp only [headBad, Bool.and_eq_true] at this
        exact this.2
      rw [heq]
      refine ⟨by rw [hevE]; decide, fun _ B' hm hgo => ?_⟩
      have hsup : Sup (clr c ((pr0.pixel + 8) / 16)) B' := by
        intro col hc'
        have hcB := hm col hc'
        refine has_clr _ _ _ (has_range hS) ?_ (hs col hcB)
        intro e
        rw [preT_eq] at hgo
        have := hgo col (by rw [htake, hcol, e])
        rw [hc'] at this; cases this
      have hE : cColl (c1 (preM i (setLow k p q))) = setLow (cColl (c1 pr0)) A F := by
        rw [hpre, c1_setLow, cColl_setLow]
      have hspec := addBoxM_spec rem hrem _ (cColl (c1 pr0)) (clr c ((pr0.pixel + 8) / 16)) _ _ _ _
        (cColl (c1 (preM i (setLow k p q)))) (by rw [hE, keyOf_setLow]) (by rw [hE]; rfl)
        (by rw [hE]; exact hbox _) (by rw [hE]; exact hphi _)
        (fun h0 => hgood _ (early_push _) h0) hb
      exact hspec.2 hevE B' hsup
  · -- no row-7 coin at the head the mask may hold: the model's frame
    simp only [hbad, ↓reduceIte, Bool.false_eq_true] at hb ⊢
    have h7 : HeadNot7 B (preM i (setLow k p q)) :=
      headNot7_of hs _ (by rw [hhb]; simpa using hbad)
    obtain ⟨m'', hbn, hcs, hh⟩ := hrs
    exact model_case _ (AccLeM.refl _) hb (tStepF_room hbn hcs i _ hh (by rw [preT_eq]; exact h7))
      (fun B' hm hgo => by rw [← hcu]; exact sup_cUpd hB hs h7 hm (by rw [← preT_eq]; exact hgo))

theorem splitPM_handles (rem : Nat) (hrem : rem ≤ 110) (c : UInt8) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) :
    HandlesM rem (splitPM (rampRow rem) rem c i k v p0 p1 q0 q1 z a) (setLow k p q) c i := by
  unfold splitPM
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hth, hlt⟩, hle⟩ := hc
    by_cases hpt : p < (0 : UInt8) - v <<< 4
    · exact HandlesM.mono (pieceM_le ..) (pieceM_handles rem hrem c i k p0 _ q0 q1 z a hz p q hp0 (by
        revert hpt hth; bv_decide) hq hg)
    · exact pieceM_handles rem hrem c i k _ p1 q0 q1 z _ hz p q (by revert hpt; bv_decide) hp1 hq hg
  · exact pieceM_handles rem hrem c i k p0 p1 q0 q1 z a hz p q hp0 hp1 hq hg

theorem stepBoxM_handles (rem : Nat) (hrem : rem ≤ 110) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In)
    (p q : UInt8) (hin : inBoxE e p q) (hg : Good (setLow k p q)) :
    HandlesM rem (stepBoxM (rampRow rem) rem k e c a i) (setLow k p q) c i := by
  obtain ⟨h0, h1, h2, h3⟩ := hin
  unfold stepBoxM
  dsimp only
  split
  · rename_i hz
    exact splitPM_handles rem hrem c i k _ _ _ _ _ true a hz.symm p q h0 h1 (fun h => by cases h) hg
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
      · refine HandlesM.mono (splitPM_le ..) (splitPM_handles rem hrem c i k _ _ _ _ _ false a hz.symm p q h0 h1 ?_ hg)
        intro _
        refine ⟨h2, ?_⟩
        rw [UInt8.le_iff_toNat_le, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]
        simp; omega
      · refine splitPM_handles rem hrem c i k _ _ _ _ _ false _ hz.symm p q h0 h1 ?_ hg
        intro _
        refine ⟨?_, h3⟩
        rw [UInt8.le_iff_toNat_le, e1]; omega
    · exact splitPM_handles rem hrem c i k _ _ _ _ _ false a hz.symm p q h0 h1 (fun _ => ⟨h2, h3⟩) hg

theorem foldl_propM {α : Type} (f : AccM → α → AccM) (hf : ∀ a y, AccLeM a (f a y)) (P : AccM → Prop)
    (hP : ∀ a b, AccLeM a b → P a → P b) (y : α) (hfy : ∀ a, P (f a y)) :
    ∀ (l : List α), y ∈ l → ∀ a : AccM, P (l.foldl f a) := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons z l ih =>
    intro hy a
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hP _ _ (foldl_leM f hf l _) (hfy a)
    · exact ih hy _

/-! ## The inputs -/

theorem collideF_down {B : Map} (hB : RoomBuf B) (d : Bool) (p : T) : collideF B d p = collideF B false p := by
  have : ∀ t3, cFeet B d t3 = cFeet B false t3 := by
    intro t3
    unfold cFeet
    have h : (tileAt B t3 0x0C 0x20 == 0x11) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rcases hB.at t3 0x0C 0x20 with e | e | e <;> rw [e]
      · exact tileAt_no11 _ _ _
      · decide
      · decide
    simp only [h, Bool.and_false, Bool.false_and]
  rw [collideF_split, collideF_split]
  simp only [coreF_split, cAfter, this]

theorem preM_sig (t : T) (i j : In) (hr : i.r = j.r) (hl : i.l = j.l) (hb : i.b = j.b) (ha : i.a = j.a)
    (hd : i.down = j.down) (hod : (i.other || i.down) = (j.other || j.down)) : preM i t = preM j t := by
  have hpre : pre i t = pre j t := by
    have hro : ∀ rawlr lr a s, routine rawlr lr a i s = routine rawlr lr a j s := fun _ _ _ _ => routine_sig _ _ _ i j _ hb hod
    unfold pre lrOf rawlrOf s1Of aOf
    simp only [hr, hl, hb, ha, hd, hro]
  unfold preM midOf setPrevA
  rw [hpre, ha]

/-- Every input acts as one of `gIn`, faithfully too. -/
theorem gIn_coverF (i : In) : ∃ j ∈ gIn, i.down = j.down ∧ ∀ t, preM i t = preM j t := by
  rcases i with ⟨r, l, b, a, o, d, tm⟩
  refine ⟨⟨r, l, b, a, (if d then false else o), d, false⟩, gIn_all _ _ _ _ _ _, rfl, fun t => ?_⟩
  apply preM_sig <;> try rfl
  cases d <;> cases o <;> rfl

theorem preM_air (t : T) (i : In) (h : t.s.st ≠ 0) : preM i t = preM (BonusDP.airIn i) t := by
  have h0 : (t.s.st == 0) = false := by simpa using h
  have h1 := s1Of_st i t.s h
  have h1' : ((s1Of i t.s).st == 0) = false := by rw [h1]; exact h0
  have hlr : lrOf (BonusDP.airIn i) t.s = lrOf i t.s := by
    unfold lrOf; rw [h0]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, BonusDP.airIn]; rfl
  have hsc : ∀ lr b, speedClass lr b (s1Of i t.s) = speedClass lr false (s1Of i t.s) := by
    intro lr b; unfold speedClass running; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hfc : ∀ lr b, frictionClass lr b (s1Of i t.s) = frictionClass lr false (s1Of i t.s) := by
    intro lr b; unfold frictionClass running; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hts : ∀ lr b, timerSet lr b (s1Of i t.s) = s1Of i t.s := by
    intro lr b; unfold timerSet; simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hro : ∀ rawlr lr a, routine rawlr lr a (BonusDP.airIn i) (s1Of i t.s) = routine rawlr lr a i (s1Of i t.s) := by
    intro rawlr lr a; unfold routine; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hpre : pre i t = pre (BonusDP.airIn i) t := by
    unfold pre
    simp only [hlr, show s1Of (BonusDP.airIn i) t.s = s1Of i t.s from rfl, hsc, hfc, hts, hro,
      show rawlrOf (BonusDP.airIn i) = rawlrOf i from rfl, show aOf (BonusDP.airIn i) = aOf i from rfl]
  have hmid : midOf i t = midOf (BonusDP.airIn i) t := by unfold midOf; rw [hpre]
  unfold preM
  rw [hmid]
  generalize tFall (midOf (BonusDP.airIn i) t) = X
  rfl

theorem HandlesM.congr {rem : Nat} {b : AccM} {t : T} {c : UInt8} {x j : In} (hp : preM x t = preM j t)
    (hd : ∀ B, RoomBuf B → tStepF B x t = tStepF B j t) (hj : HandlesM rem b t c j) : HandlesM rem b t c x := by
  intro hb B hrs hs
  have hpt : preT x t = preT j t := by rw [preT_eq, preT_eq, hp]
  have hrs' : RoomStep B j t := by unfold RoomStep at *; rw [← hpt]; exact hrs
  rw [hd B hrs.buf, hpt]
  exact hj hb B hrs' hs

theorem stepAllM_handles (rem : Nat) (hrem : rem ≤ 110) (k : T) (v : UInt64) (a : AccM) (p q : UInt8)
    (hin : inBoxE (boxOf v) p q) (hg : Good (setLow k p q)) (x : In) :
    HandlesM rem (stepAllM (rampRow rem) rem a k v) (setLow k p q) (maskOf v) x := by
  unfold stepAllM
  rw [← Array.foldl_toList]
  have key : ∀ (L : Array In) (j : In), j ∈ L → preM x (setLow k p q) = preM j (setLow k p q) →
      (∀ B, RoomBuf B → tStepF B x (setLow k p q) = tStepF B j (setLow k p q)) →
      HandlesM rem (L.toList.foldl (stepBoxM (rampRow rem) rem k (boxOf v) (maskOf v)) a) (setLow k p q) (maskOf v) x := by
    intro L j hj hp hd
    refine HandlesM.congr hp hd ?_
    exact foldl_propM (stepBoxM (rampRow rem) rem k (boxOf v) (maskOf v)) (fun a i => stepBoxM_le _ _ k _ _ a i)
      (fun b => HandlesM rem b (setLow k p q) (maskOf v) j) (fun _ _ h1 h2 => HandlesM.mono h1 h2) j
      (fun a => stepBoxM_handles rem hrem k _ _ a j p q hin hg) L.toList (Array.mem_toList_iff.mpr hj) a
  split
  · obtain ⟨j, hj, hd, hp⟩ := gIn_coverF x
    refine key gIn j hj (hp _) fun B _ => ?_
    unfold tStepF; rw [preT_eq, preT_eq, hp, hd]
  · rename_i hst
    have hst' : (setLow k p q).s.st ≠ 0 := by
      rw [setLow_st]; simpa using hst
    have hp := preM_air _ x hst'
    refine key aIn (BonusDP.airIn x) (BonusDP.airIn_mem x) hp fun B hB => ?_
    unfold tStepF; rw [preT_eq, preT_eq, hp, collideF_down hB, collideF_down hB (BonusDP.airIn x).down]

/-! ## The layer -/

theorem nextChunkM_handles (rem : Nat) (hrem : rem ≤ 110) (nt c : Nat) (arr : Array (T × UInt64)) (t : T) (v : UInt64)
    (hmem : (keyOf t, v) ∈ arr) (hc : (hash (keyOf t)).toNat % nt = c) (hin : inBoxE (boxOf v) t.pos.toUInt8 t.s.f)
    (hg : Good t) (x : In) : HandlesM rem (nextChunkM (rampRow rem) rem nt c arr) t (maskOf v) x := by
  unfold nextChunkM
  rw [← Array.foldl_toList]
  have hg' : Good (setLow (keyOf t) t.pos.toUInt8 t.s.f) := by rw [setLow_key]; exact hg
  have := foldl_propM (fun a ke => if (hash ke.1).toNat % nt == c then stepAllM (rampRow rem) rem a ke.1 ke.2 else a)
    (fun a ke => by split; exact stepAllM_le ..; exact AccLeM.refl _)
    (fun b => HandlesM rem b (setLow (keyOf t) t.pos.toUInt8 t.s.f) (maskOf v) x) (fun _ _ h1 h2 => HandlesM.mono h1 h2)
    (keyOf t, v) (fun a => by
      dsimp only
      rw [show ((hash (keyOf t)).toNat % nt == c) = true by simp [hc]]; simp only [↓reduceIte]
      exact stepAllM_handles rem hrem (keyOf t) v a _ _ hin hg' x)
    arr.toList (Array.mem_toList_iff.mpr hmem) ⟨{}, false⟩
  rw [setLow_key] at this
  exact this

theorem mergeIntoM_eq (g h : LayerM) : mergeIntoM g h = g.toList.foldl (fun acc kv => addEntryM acc kv.1 kv.2) h := by
  unfold mergeIntoM; rw [Std.HashMap.fold_eq_foldl_toList]

theorem foldl_entriesM_mono (L : List (T × UInt64)) : ∀ h t B, CoversM h t B →
    CoversM (L.foldl (fun acc kv => addEntryM acc kv.1 kv.2) h) t B := by
  induction L with
  | nil => intro h t B hc; exact hc
  | cons kv L ih => intro h t B hc; exact ih _ _ _ (addEntryM_mono _ _ _ _ _ hc)

theorem mergeIntoM_mono (g h : LayerM) (t : T) (B : Map) (hc : CoversM h t B) : CoversM (mergeIntoM g h) t B := by
  rw [mergeIntoM_eq]; exact foldl_entriesM_mono _ _ _ _ hc

theorem mergeIntoM_left (g h : LayerM) (t : T) (B : Map) (hc : CoversM g t B) : CoversM (mergeIntoM g h) t B := by
  obtain ⟨e, he, hb, hs⟩ := hc
  have hmem : (keyOf t, e) ∈ g.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
  rw [mergeIntoM_eq]
  generalize g.toList = L at hmem
  induction L generalizing h with
  | nil => cases hmem
  | cons kv L ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact foldl_entriesM_mono _ _ _ _ (addEntryM_new _ _ _ _ _ rfl hb hs)
    · exact ih _ hm

theorem mergeAccM_left (a b : AccM) : AccLeM a (mergeAccM a b) :=
  ⟨fun h => by simp [mergeAccM, h], fun t B h => mergeIntoM_mono _ _ _ _ h⟩
theorem mergeAccM_right (a b : AccM) : AccLeM b (mergeAccM a b) :=
  ⟨fun h => by simp [mergeAccM, h], fun t B h => mergeIntoM_left _ _ _ _ h⟩

theorem foldl_mergeM_ge (L : List AccM) : ∀ a, ∀ b ∈ L, AccLeM b (L.foldl mergeAccM a) := by
  induction L with
  | nil => intro a b h; cases h
  | cons c L ih =>
    intro a b hb
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact AccLeM.trans (mergeAccM_right _ _) (foldl_leM mergeAccM (fun a y => mergeAccM_left a y) L _)
    · exact ih _ _ hb

/-- **One layer**: every state a layer stands for moves, under every input and on every room buffer its mask holds,
into the next layer or a state that can't fire, and fires nothing. -/
theorem nextParM_handles (nt : Nat) (hnt : 0 < nt) (rem : Nat) (hrem : rem ≤ 110) (l : LayerM) (t : T) (v : UInt64)
    (he : l[keyOf t]? = some v) (hin : inBoxE (boxOf v) t.pos.toUInt8 t.s.f) (hg : Good t) (x : In) :
    HandlesM rem (nextParM nt rem l) t (maskOf v) x := by
  have hmem : (keyOf t, v) ∈ l.toArray := Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr he
  unfold nextParM
  dsimp only
  have htasks : ((List.range nt).map fun c => Task.spawn fun _ => nextChunkM (rampRow rem) rem nt c l.toArray).map Task.get =
      (List.range nt).map fun c => nextChunkM (rampRow rem) rem nt c l.toArray := by
    rw [List.map_map]; rfl
  rw [htasks]
  have hcm : (hash (keyOf t)).toNat % nt ∈ List.range nt := List.mem_range.mpr (Nat.mod_lt _ hnt)
  have hm := List.mem_map_of_mem (f := fun c => nextChunkM (rampRow rem) rem nt c l.toArray) hcm
  have hh := nextChunkM_handles rem hrem nt _ l.toArray t v hmem rfl hin hg x
  split
  · rename_i e
    rw [e] at hm; cases hm
  · rename_i a as e
    rw [e] at hm
    rcases List.mem_cons.mp hm with ha | ha
    · rw [ha] at hh
      exact HandlesM.mono (foldl_leM mergeAccM (fun a y => mergeAccM_left a y) as a) hh
    · exact HandlesM.mono (foldl_mergeM_ge as a _ ha) hh

/-! ## The search -/

/-- **The search's verdict**: if it finishes, no state its first layer stands for, with a buffer its mask holds, can
fire the side pipe in the frames it covered. -/
theorem runFromM_sound (nt : Nat) (hnt : 0 < nt) (fuel : Nat) : ∀ f l, runFromM nt fuel f l = true → f + fuel = T0 →
    ∀ n, n ≤ fuel → ∀ t B, Good t → CoversM l t B → ¬ FCanFire n t B := by
  induction fuel with
  | zero => intro f l _ _ n hn t B _ _ h; rw [Nat.le_zero.mp hn] at h; exact h
  | succ m ih =>
    intro f l hr hf n
    simp only [runFromM, Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨hbad, hrest⟩ := hr
    have hrem : T0 - f - 1 = m := by omega
    rw [hrem] at hbad hrest
    induction n with
    | zero => intro _ t B _ _ h; exact h
    | succ n ihn =>
      intro hn t B hg hc hcf
      rcases hcf with ⟨B', hm, hcf⟩ | ⟨x, hrs, hx⟩
      · exact ihn (by omega) t B' hg (hc.mono hm) hcf
      · obtain ⟨v, he, hin, hs⟩ := hc
        have hh := nextParM_handles nt hnt m (by unfold T0 at hf; omega) l t v he hin hg x hbad B hrs hs
        rcases hx with hx | ⟨hx0, B', hm, hgone, hx⟩
        · exact hh.1 hx
        · rcases hh.2 hx0 B' hm hgone with hcov | hdead
          · exact ih (f + 1) _ hrest (by omega) n (by omega) _ B' (goodG x t _ (tStepF_push B x t) hg hx0) hcov hx
          · exact hdead (fCanFire_le (by omega) hx)

theorem startM_covers {B : Map} (hB : RoomBuf B) : CoversM startM bonusStart B := by
  refine ⟨pkM (pk 0 0 0 0) 0x7F, ?_, ?_, ?_⟩
  · unfold startM; rw [Std.HashMap.getElem?_insert_self]
  · rw [pkM_box]
    unfold inBoxE
    obtain ⟨c0, c1, c2, c3⟩ := b_pk 0 0 0 0
    rw [c0, c1, c2, c3]
    decide
  · rw [pkM_mask]
    intro col hc
    obtain ⟨h1, h2, -⟩ := hB.geom.1 col 7 (by decide) hc
    exact has_7F col h1 h2

/-- **The faithful bound**: if the search finishes, then from the entry, on any room buffer, no run of at most 110
ticks (faithful frames and stills) fires the side pipe. -/
theorem faith_bound (h : runFromM 2 110 0 startM = true) (B : Map) (hB : RoomBuf B) : ¬ FCanFire 110 bonusStart B :=
  runFromM_sound 2 (by decide) 110 0 startM h rfl 110 (Nat.le_refl _) bonusStart B good_start (startM_covers hB)

end Smb.Goal.BonusFaithDP

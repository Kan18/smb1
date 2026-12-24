import Smb.Bound.BonusFaithDPSound
import Smb.RoomSearch
import Smb.Level.Room.WalkPlace

/-!
# What the room's search shows of a frame

`search_step`: if the search of `RoomSearch` finishes, then from a state its layer `f` stands for (`CoversM`), with a block buffer of the room, any
input finds him in place (`InPlace`), and he lands in a state of layer `f + 1`, or in one from which he cannot get to pixel 195 in the frames
that are left (`Far`). The proof is that of `BonusFaithDPSound`, with `Far` for "cannot fire".
-/
namespace Smb.Goal.BonusFaithDP
open Smb Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusDP
open Smb.Routine.BonusBG (tStepF collideF coreF HeadNot7 RoomGeom tStepF_room)
open Smb.Routine.BonusBufSub (Bounce HeadOk preT)
open Smb.Routine.BonusMapKeep (CoinSub)

/-- In `rem` frames he does not get to pixel 195, however he speeds up. -/
def Far (rem : Nat) (t : T) : Prop := 0x100 ≤ t.pos ∧ t.pos.toNat + rampOf t.s.v rem < need

theorem lost_far (rem : Nat) (r : T) (phi : UInt8) (h : lost (rampRow rem) r phi = true)
    (t : T) (hk : keyOf t = keyOf r) (hp : t.pos.toUInt8 ≤ phi) : Far rem t := by
  obtain ⟨k1, -, -, -, k5⟩ := keyOf_fields hk
  unfold lost xPruned at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, -, h2⟩ := h
  rw [rampRow_get] at h2
  have hpos := pos_split t
  rw [k5] at hpos
  have hp' := UInt8.le_iff_toNat_le.mp hp
  refine ⟨?_, by rw [k1]; omega⟩
  revert k5 h0
  generalize t.pos = x; generalize r.pos = y
  intro h0 k5; bv_decide

theorem fits_setLow (t : T) (a b : UInt8) : fits (setLow t a b) = fits t := by
  have e (x y : Nat) : tileAt bonusMap (setLow t a b) x y = tileAt bonusMap t x y := by
    unfold tileAt; rw [pixel_setLow]; rfl
  unfold fits brickHead
  rw [pixel_setLow, e]; rfl

theorem addBoxS_le (rt : Array Nat) (a : AccM) (r : T) (c plo phi flo fhi : UInt8) :
    AccLeM a (addBoxS rt a r c plo phi flo fhi) := by
  obtain ⟨h, bad⟩ := a
  unfold addBoxS
  dsimp only
  split
  · exact ⟨fun hb => by simp only at hb; simp [hb], fun t B hc => hc⟩
  · split
    · exact AccLeM.refl _
    · exact ⟨id, fun t B hc => addEntryM_mono _ _ _ t B hc⟩

theorem pieceS_le (rt : Array Nat) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccLeM a (pieceS rt c i k p0 p1 q0 q1 z a) := by
  unfold pieceS
  dsimp only
  split
  · exact ⟨fun _ => rfl, fun _ _ h => h⟩
  · split
    · exact AccLeM.trans (addBoxS_le ..) (addBoxS_le ..)
    · exact addBoxS_le ..

theorem splitPS_le (rt : Array Nat) (c : UInt8) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccLeM a (splitPS rt c i k v p0 p1 q0 q1 z a) := by
  unfold splitPS
  dsimp only
  split
  · exact AccLeM.trans (pieceS_le ..) (pieceS_le ..)
  · exact pieceS_le ..

theorem stepBoxS_le (rt : Array Nat) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In) :
    AccLeM a (stepBoxS rt k e c a i) := by
  unfold stepBoxS
  dsimp only
  split
  · exact splitPS_le ..
  · split
    · exact AccLeM.trans (splitPS_le ..) (splitPS_le ..)
    · exact splitPS_le ..

theorem stepAllS_le (rt : Array Nat) (a : AccM) (k : T) (v : UInt64) : AccLeM a (stepAllS rt a k v) := by
  unfold stepAllS
  rw [← Array.foldl_toList]
  exact foldl_leM _ (fun a i => stepBoxS_le rt k _ _ a i) _ _

/-- After `b`, a faithful frame `x` from `t` on a room buffer the mask `c` holds is accounted for: it fires nothing,
and with the next buffer it lands in `b` or in a state that can't fire. -/
def HandlesS (rem : Nat) (b : AccM) (t : T) (c : UInt8) (x : In) : Prop :=
  b.bad = false → ∀ B, RoomStep B x t → Sup c B → fits (preM x t) = true ∧ (tStepF B x t).evt ≠ 1 ∧
    ((tStepF B x t).evt = 0 → ∀ B', CoinMono B' B → CoinGone B (preT x t) B' →
      CoversM b.h (tStepF B x t) B' ∨ Far rem (tStepF B x t))

theorem HandlesS.mono {rem : Nat} {a b : AccM} {t : T} {c : UInt8} {x : In} (hab : AccLeM a b)
    (h : HandlesS rem a t c x) : HandlesS rem b t c x := by
  intro hb B hrs hs
  have ha : a.bad = false := by
    cases h' : a.bad
    · rfl
    · rw [hab.1 h'] at hb; cases hb
  obtain ⟨h0, h1, h2⟩ := h ha B hrs hs
  exact ⟨h0, h1, fun h0 B' hm hg => (h2 h0 B' hm hg).imp (hab.2 _ _) id⟩

theorem addBoxS_spec (rem : Nat) (a : AccM) (r0 : T) (c plo phi flo fhi : UInt8) (t' : T)
    (hk : keyOf t' = keyOf r0) (he : t'.evt = r0.evt) (hin : inBoxE (pk plo phi flo fhi) t'.pos.toUInt8 t'.s.f)
    (hphi : t'.pos.toUInt8 ≤ phi) (hg : t'.evt = 0 → Good t')
    (hb : (addBoxS (rampRow rem) a r0 c plo phi flo fhi).bad = false) :
    t'.evt ≠ 1 ∧ (t'.evt = 0 → ∀ B', Sup c B' →
      CoversM (addBoxS (rampRow rem) a r0 c plo phi flo fhi).h t' B' ∨ Far rem t') := by
  obtain ⟨h, bad⟩ := a
  unfold addBoxS at hb ⊢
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
    by_cases h2 : lost (rampRow rem) r0 phi = true
    · simp only [h2, ↓reduceIte]
      exact Or.inr (lost_far rem r0 phi h2 t' hk hphi)
    · simp only [h2, ↓reduceIte, Bool.false_eq_true]
      exact Or.inl (addEntryM_new _ _ _ _ _ hk (by rw [pkM_box]; exact hin) (by rw [pkM_mask]; exact hs))

theorem pieceS_handles (rem : Nat) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) :
    HandlesS rem (pieceS (rampRow rem) c i k p0 p1 q0 q1 z a) (setLow k p q) c i := by
  intro hb B hrs hs
  unfold pieceS at hb ⊢
  dsimp only at hb ⊢
  by_cases hf : fits (preM i (setLow k p0 q0)) = true
  case neg => simp only [Bool.not_eq_true] at hf; simp only [hf, Bool.not_false, Bool.true_or, ↓reduceIte] at hb; cases hb
  simp only [hf, Bool.not_true, Bool.false_or] at hb ⊢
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
  refine ⟨by rw [hpsh, fits_setLow]; exact hf, ?_⟩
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
        CoversM (addBoxS (rampRow rem) a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).h (tStep bonusMap i (setLow k p q)) B' ∨
        Far rem (tStep bonusMap i (setLow k p q))) ∨
      (addBoxS (rampRow rem) a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).bad = true := by
    intro a1 _
    cases hb1 : (addBoxS (rampRow rem) a1 r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
          (if z then r0.s.f else r0.s.f + (q1 - q0))).bad
    · left
      exact addBoxS_spec rem a1 r0 (cUpd c pr0) _ _ _ _ (tStep bonusMap i (setLow k p q))
        (by rw [hsh, keyOf_setLow]) (by rw [hsh]; rfl) (by rw [hsh]; exact hbox r0) (by rw [hsh]; exact hphi r0)
        (fun h0 => hgood _ (by rw [Smb.Routine.BonusBufSub.tStep_pre, preT_eq]; exact collide_push _ _ _) h0) hb1
    · right; rfl
  -- the frame is the model's, with the mask `cUpd`
  have model_case : ∀ b : AccM, AccLeM (addBoxS (rampRow rem) a r0 (cUpd c pr0) r0.pos.toUInt8
        (r0.pos.toUInt8 + (p1 - p0)) r0.s.f (if z then r0.s.f else r0.s.f + (q1 - q0))) b → b.bad = false →
      tStepF B i (setLow k p q) = tStep bonusMap i (setLow k p q) →
      (∀ B', CoinMono B' B → CoinGone B (preT i (setLow k p q)) B' → Sup (cUpd c pr0) B') →
      (tStepF B i (setLow k p q)).evt ≠ 1 ∧ ((tStepF B i (setLow k p q)).evt = 0 → ∀ B', CoinMono B' B →
        CoinGone B (preT i (setLow k p q)) B' →
        CoversM b.h (tStepF B i (setLow k p q)) B' ∨ Far rem (tStepF B i (setLow k p q))) := by
    intro b hle hbb heq hsup
    have hb1 : (addBoxS (rampRow rem) a r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
        (if z then r0.s.f else r0.s.f + (q1 - q0))).bad = false := by
      cases h' : (addBoxS (rampRow rem) a r0 (cUpd c pr0) r0.pos.toUInt8 (r0.pos.toUInt8 + (p1 - p0)) r0.s.f
        (if z then r0.s.f else r0.s.f + (q1 - q0))).bad
      · rfl
      · rw [hle.1 h'] at hbb; cases hbb
    have ha : a.bad = false := by
      cases h' : a.bad
      · rfl
      · rw [(addBoxS_le (rampRow rem) a r0 _ _ _ _ _).1 h'] at hb1; cases hb1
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
    have hle1 := addBoxS_le (rampRow rem) (addBoxS (rampRow rem) a r0 (cUpd c pr0) r0.pos.toUInt8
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
      have hspec := addBoxS_spec rem _ (cColl (c1 pr0)) (clr c ((pr0.pixel + 8) / 16)) _ _ _ _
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

theorem splitPS_handles (rem : Nat) (c : UInt8) (i : In) (k : T) (v p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) (hz : z = Zc i k.s) (p q : UInt8) (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq : z = false → q0 ≤ q ∧ q ≤ q1)
    (hg : Good (setLow k p q)) :
    HandlesS rem (splitPS (rampRow rem) c i k v p0 p1 q0 q1 z a) (setLow k p q) c i := by
  unfold splitPS
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hth, hlt⟩, hle⟩ := hc
    by_cases hpt : p < (0 : UInt8) - v <<< 4
    · exact HandlesS.mono (pieceS_le ..) (pieceS_handles rem c i k p0 _ q0 q1 z a hz p q hp0 (by
        revert hpt hth; bv_decide) hq hg)
    · exact pieceS_handles rem c i k _ p1 q0 q1 z _ hz p q (by revert hpt; bv_decide) hp1 hq hg
  · exact pieceS_handles rem c i k p0 p1 q0 q1 z a hz p q hp0 hp1 hq hg

theorem stepBoxS_handles (rem : Nat) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In)
    (p q : UInt8) (hin : inBoxE e p q) (hg : Good (setLow k p q)) :
    HandlesS rem (stepBoxS (rampRow rem) k e c a i) (setLow k p q) c i := by
  obtain ⟨h0, h1, h2, h3⟩ := hin
  unfold stepBoxS
  dsimp only
  split
  · rename_i hz
    exact splitPS_handles rem c i k _ _ _ _ _ true a hz.symm p q h0 h1 (fun h => by cases h) hg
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
      · refine HandlesS.mono (splitPS_le ..) (splitPS_handles rem c i k _ _ _ _ _ false a hz.symm p q h0 h1 ?_ hg)
        intro _
        refine ⟨h2, ?_⟩
        rw [UInt8.le_iff_toNat_le, UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp; omega)]
        simp; omega
      · refine splitPS_handles rem c i k _ _ _ _ _ false _ hz.symm p q h0 h1 ?_ hg
        intro _
        refine ⟨?_, h3⟩
        rw [UInt8.le_iff_toNat_le, e1]; omega
    · exact splitPS_handles rem c i k _ _ _ _ _ false a hz.symm p q h0 h1 (fun _ => ⟨h2, h3⟩) hg

theorem HandlesS.congr {rem : Nat} {b : AccM} {t : T} {c : UInt8} {x j : In} (hp : preM x t = preM j t)
    (hd : ∀ B, RoomBuf B → tStepF B x t = tStepF B j t) (hj : HandlesS rem b t c j) : HandlesS rem b t c x := by
  intro hb B hrs hs
  have hpt : preT x t = preT j t := by rw [preT_eq, preT_eq, hp]
  have hrs' : RoomStep B j t := by unfold RoomStep at *; rw [← hpt]; exact hrs
  rw [hd B hrs.buf, hpt, hp]
  exact hj hb B hrs' hs

theorem stepAllS_handles (rem : Nat) (k : T) (v : UInt64) (a : AccM) (p q : UInt8)
    (hin : inBoxE (boxOf v) p q) (hg : Good (setLow k p q)) (x : In) :
    HandlesS rem (stepAllS (rampRow rem) a k v) (setLow k p q) (maskOf v) x := by
  unfold stepAllS
  rw [← Array.foldl_toList]
  have key : ∀ (L : Array In) (j : In), j ∈ L → preM x (setLow k p q) = preM j (setLow k p q) →
      (∀ B, RoomBuf B → tStepF B x (setLow k p q) = tStepF B j (setLow k p q)) →
      HandlesS rem (L.toList.foldl (stepBoxS (rampRow rem) k (boxOf v) (maskOf v)) a) (setLow k p q) (maskOf v) x := by
    intro L j hj hp hd
    refine HandlesS.congr hp hd ?_
    exact foldl_propM (stepBoxS (rampRow rem) k (boxOf v) (maskOf v)) (fun a i => stepBoxS_le _ k _ _ a i)
      (fun b => HandlesS rem b (setLow k p q) (maskOf v) j) (fun _ _ h1 h2 => HandlesS.mono h1 h2) j
      (fun a => stepBoxS_handles rem k _ _ a j p q hin hg) L.toList (Array.mem_toList_iff.mpr hj) a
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

theorem nextChunkS_handles (rem : Nat) (nt c : Nat) (arr : Array (T × UInt64)) (t : T) (v : UInt64)
    (hmem : (keyOf t, v) ∈ arr) (hc : (hash (keyOf t)).toNat % nt = c) (hin : inBoxE (boxOf v) t.pos.toUInt8 t.s.f)
    (hg : Good t) (x : In) : HandlesS rem (nextChunkS (rampRow rem) nt c arr) t (maskOf v) x := by
  unfold nextChunkS
  rw [← Array.foldl_toList]
  have hg' : Good (setLow (keyOf t) t.pos.toUInt8 t.s.f) := by rw [setLow_key]; exact hg
  have := foldl_propM (fun a ke => if (hash ke.1).toNat % nt == c then stepAllS (rampRow rem) a ke.1 ke.2 else a)
    (fun a ke => by split; exact stepAllS_le ..; exact AccLeM.refl _)
    (fun b => HandlesS rem b (setLow (keyOf t) t.pos.toUInt8 t.s.f) (maskOf v) x) (fun _ _ h1 h2 => HandlesS.mono h1 h2)
    (keyOf t, v) (fun a => by
      dsimp only
      rw [show ((hash (keyOf t)).toNat % nt == c) = true by simp [hc]]; simp only [↓reduceIte]
      exact stepAllS_handles rem (keyOf t) v a _ _ hin hg' x)
    arr.toList (Array.mem_toList_iff.mpr hmem) ⟨{}, false⟩
  rw [setLow_key] at this
  exact this

/-- **One layer**: every state a layer stands for moves, under every input and on every room buffer its mask holds,
into the next layer or a state that can't fire, and fires nothing. -/
theorem nextParS_handles (nt : Nat) (hnt : 0 < nt) (rem : Nat) (l : LayerM) (t : T) (v : UInt64)
    (he : l[keyOf t]? = some v) (hin : inBoxE (boxOf v) t.pos.toUInt8 t.s.f) (hg : Good t) (x : In) :
    HandlesS rem (nextParS nt rem l) t (maskOf v) x := by
  have hmem : (keyOf t, v) ∈ l.toArray := Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr he
  unfold nextParS
  dsimp only
  have htasks : ((List.range nt).map fun c => Task.spawn fun _ => nextChunkS (rampRow rem) nt c l.toArray).map Task.get =
      (List.range nt).map fun c => nextChunkS (rampRow rem) nt c l.toArray := by
    rw [List.map_map]; rfl
  rw [htasks]
  have hcm : (hash (keyOf t)).toNat % nt ∈ List.range nt := List.mem_range.mpr (Nat.mod_lt _ hnt)
  have hm := List.mem_map_of_mem (f := fun c => nextChunkS (rampRow rem) nt c l.toArray) hcm
  have hh := nextChunkS_handles rem nt _ l.toArray t v hmem rfl hin hg x
  split
  · rename_i e
    rw [e] at hm; cases hm
  · rename_i a as e
    rw [e] at hm
    rcases List.mem_cons.mp hm with ha | ha
    · rw [ha] at hh
      exact HandlesS.mono (foldl_leM mergeAccM (fun a y => mergeAccM_left a y) as a) hh
    · exact HandlesS.mono (foldl_mergeM_ge as a _ ha) hh


/-! ## The search -/

theorem runFromS_layers (nt : Nat) (fuel : Nat) : ∀ f, runFromS nt fuel f (layerS nt f) = true →
    ∀ i, f ≤ i → i < f + fuel → (nextParS nt (T0 - i - 1) (layerS nt i)).bad = false := by
  induction fuel with
  | zero => intro f _ i h1 h2; omega
  | succ m ih =>
    intro f hr i h1 h2
    simp only [runFromS, Bool.and_eq_true, Bool.not_eq_true'] at hr
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact hr.1
    · exact ih (f + 1) hr.2 i h1 (by omega)

/-- A head at no brick of the room is clear on its buffers. -/
theorem clear_of_fits {B : Map} (hB : RoomBuf B) {p : T} (h : brickHead p = false) : Smb.Model.Game.RoomContact.ClearHead B p := by
  intro h1 h2 h3 h4
  dsimp only
  simp only [brickHead, h1, h2, h3, h4, decide_true, Bool.true_and, beq_self_eq_true, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    Bool.not_eq_false'] at h
  rcases hB.at p 8 18 with e | e | e <;> rw [e]
  · rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · exact .inl rfl
  · exact .inr (.inr (by decide))

private theorem page {p : UInt32} (a : (1 : UInt32) ≤ p >>> (8 : UInt32)) (b : p >>> (8 : UInt32) < (240 : UInt32)) : p >>> 16 = 0 := by bv_decide
private theorem lows {p : UInt32} (a : (1 : UInt32) ≤ p >>> (8 : UInt32)) (b : p >>> (8 : UInt32) < (240 : UInt32)) : 0x100 ≤ p ∧ p < 0xF000 := by
  constructor <;> bv_decide

theorem inPlace_of {B : Map} {x : In} {t : T} (hB : RoomBuf B) (h : fits (preM x t) = true) (fire : (tStepF B x t).evt ≠ 1) :
    Smb.Level.Room.InPlace B x t := by
  rw [← preT_eq] at h
  simp only [fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a : (1 : UInt32) ≤ (preT x t).pos >>> (8 : UInt32) := UInt32.le_iff_toNat_le.2 h4
  have b : (preT x t).pos >>> (8 : UInt32) < (240 : UInt32) := UInt32.lt_iff_toNat_lt.2 h5
  exact ⟨⟨page a b, h1, h2, h3, clear_of_fits hB h6, fire⟩, lows a b⟩

/-- **A frame of the search.** -/
theorem search_step {nt : Nat} (hnt : 0 < nt) (ok : runFromS nt T0 0 (layerS nt 0) = true) {f : Nat} (hf : f < T0) {t : T} {B : Map}
    (hg : Good t) (hc : CoversM (layerS nt f) t B) (x : In) (hrs : RoomStep B x t) :
    Smb.Level.Room.InPlace B x t ∧ ((tStepF B x t).evt = 0 → Good (tStepF B x t) ∧ ∀ B', CoinMono B' B → CoinGone B (preT x t) B' →
      CoversM (layerS nt (f + 1)) (tStepF B x t) B' ∨ Far (T0 - f - 1) (tStepF B x t)) := by
  obtain ⟨v, he, hin, hs⟩ := hc
  obtain ⟨h0, h1, h2⟩ := nextParS_handles nt hnt (T0 - f - 1) (layerS nt f) t v he hin hg x (runFromS_layers nt T0 0 ok f (Nat.zero_le _) (by omega)) B hrs hs
  exact ⟨inPlace_of hrs.buf h0 h1, fun e => ⟨goodG x t _ (tStepF_push B x t) hg e, h2 e⟩⟩

#print axioms search_step
end Smb.Goal.BonusFaithDP

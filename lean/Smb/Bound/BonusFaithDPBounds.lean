import Smb.Bound.BonusFaithDP
import Smb.Bound.BonusRangeDPSound
import Smb.Bound.BonusBG

/-!
# The faithful step obeys the range search's bounds

`BonusBG.tStepF` is the frame with the ROM's early returns on coins, on a live buffer of the room (`RoomBuf`: some
coins taken, some ceiling bricks bouncing). It changes the state only as `collide` can (`collideF_push`), so
`BonusRangeDPBounds`' frame bounds hold for it (`x_stepG`, `y_stepG`), and it fires the side pipe only from the floor
by the mouth (`event_posF`).

`FCanFire n t B`: within `n` ticks, through stills (coins may go) and faithful frames on room buffers (each frame's
taken coin gone afterwards, no coin coming back), the side pipe fires. `xPruned_deadF`, `yPruned_deadF`: the range
search's pruning drops only states that can't, for every buffer.
-/

namespace Smb.Goal.BonusFaithDP
open Smb Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusDP
open Smb.Routine.BonusBG (tStepF collideF coreF HeadNot7 RoomGeom roomGeom_bonus)
open Smb.Routine.BonusBufSub (Bounce HeadOk preT)
open Smb.Routine.BonusMapKeep (CoinSub body sides act sideTile_v feetV)

theorem rowN_eq (y : UInt8) (a : Nat) : rowN y a = Smb.Routine.BonusBG.rowN y a := rfl

theorem preT_eq (i : In) (t : T) : preT i t = preM i t := by
  unfold preM setPrevA; rw [midOf_eq]; unfold preT; dsimp only

theorem preM_pos (i : In) (t : T) : (preM i t).pos = (midOf i t).pos := by
  unfold preM; rw [setPrevA_pos, tFall_pos]

theorem preM_v (i : In) (t : T) : (preM i t).s.v = (midOf i t).s.v := by
  unfold preM; rw [setPrevA_v, tFall_v]

/-! ## The faithful collision only pushes -/

theorem body_cAfter (m : Map) (d : Bool) (t : T) : body m d t = cAfter m d t := by
  unfold body cAfter cSides sides act
  simp only [sideTile_v]
  rfl

theorem collideF_split (m : Map) (d : Bool) (t : T) : collideF m d t =
    (if (c1 t).yh != 1 then c1 t else if (cColl (c1 t)).s.y ≥ 0xCF then cColl (c1 t) else coreF m d (cColl (c1 t))) :=
  rfl

theorem coreF_split (m : Map) (d : Bool) (t2 : T) : coreF m d t2 =
    (if t2.s.y ≥ 0x10 && coinT (tileAt m t2 8 0x12) then t2 else
      if coinT (tileAt m (headCheck m t2) 3 0x20) ||
          (tileAt m (headCheck m t2) 3 0x20 == 0 && coinT (tileAt m (headCheck m t2) 0x0C 0x20)) then headCheck m t2
      else cAfter m d (headCheck m t2)) := by
  unfold coreF; simp only [body_cAfter]

theorem collideF_push (m : Map) (d : Bool) (t : T) : Push t (collideF m d t) := by
  rw [collideF_split]
  have k1 := c1_keep t
  have k2 := keep_trans k1 (cColl_keep _)
  have k3 := keep_trans k2 (headCheck_keep m _)
  split
  · exact keep_push k1 (push_refl _)
  · split
    · exact keep_push k2 (push_refl _)
    · rw [coreF_split]
      split
      · exact keep_push k2 (push_refl _)
      · split
        · exact keep_push k3 (push_refl _)
        · exact keep_push k3 (cAfter_push _ _ _)

theorem tStepF_push (B : Map) (i : In) (t : T) : Push (preM i t) (tStepF B i t) := by
  unfold tStepF; rw [preT_eq]; exact collideF_push _ _ _

/-! ## A frame's bounds, for any collision that only pushes -/

/-- `BonusDP.x_step` for a frame's result `r` pushed from the state after the move. -/
theorem x_stepG (i : In) (t r : T) (hr : Push (preM i t) r) (hv : speedOk t.s.v = true) (hp : t.pos.toNat < 2 ^ 24)
    (h1 : -(2 ^ 22) + 640 ≤ sq t.pos) (h2 : sq t.pos ≤ 2 ^ 22 - 640) :
    pvN (midOf i t).s.v ≤ pvN t.s.v + 2 ∧ pvN (midOf i t).s.v ≤ 40 ∧ speedOk r.s.v = true ∧
      pvN r.s.v ≤ pvN (midOf i t).s.v ∧ r.pos.toNat < 2 ^ 24 ∧
      sq (midOf i t).pos ≤ sq t.pos + 16 * pvN (midOf i t).s.v ∧
      sq r.pos ≤ sq t.pos + max (16 * pvN (midOf i t).s.v) 256 ∧
      sq t.pos - 640 ≤ sq r.pos := by
  have hs := s3_step i t hv
  have hv3 : (midOf i t).s.v = (s3Of (pre i t) t.coll).v := by rw [midOf_mk]
  rw [← hv3] at hs
  obtain ⟨hok3, hpv⟩ := hs
  have hpvN : pvN (midOf i t).s.v ≤ pvN t.s.v + 2 ∧ pvN (midOf i t).s.v ≤ 40 := by
    rw [pvN_eq, pvN_eq]
    have : (pvU t.s.v).toNat ≤ 40 := by
      simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at hv
      have : pvU t.s.v ≤ 40 := by unfold pvU; bv_decide
      exact UInt8.le_iff_toNat_le.mp this
    have h' := UInt8.le_iff_toNat_le.mp hpv.1
    have h'' := UInt8.le_iff_toNat_le.mp hpv.2
    rw [UInt8.toNat_add] at h'
    simp only [show (2 : UInt8).toNat = 2 from rfl, show (40 : UInt8).toNat = 40 from rfl] at h' h''
    omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := speedOk_sv _ hok3
  have hX := sq_movePos t.pos (midOf i t).s.v hp (by omega) (by omega)
  rw [← midOf_pos_eq] at hX
  have hXlt : (midOf i t).pos.toNat < 2 ^ 24 := by rw [midOf_pos_eq]; exact movePos_lt _ _
  have hpush : PV (midOf i t).pos (midOf i t).s.v r.pos r.s.v := by
    have := hr.1; rwa [preM_pos, preM_v] at this
  have hXb1 : -(2 ^ 22) ≤ sq (midOf i t).pos := by omega
  have hXb2 : sq (midOf i t).pos ≤ 2 ^ 22 := by omega
  rcases hpush with ⟨hp', hv'⟩ | ⟨hv', hp', hc⟩ | ⟨hv', hp', hc⟩
  · rw [hp', hv']
    exact ⟨hpvN.1, hpvN.2, hok3, Nat.le_refl _, hXlt, by omega, by omega, by omega⟩
  · have := sq_plus _ hXb1 hXb2 hXlt
    rw [hp', hv']
    refine ⟨hpvN.1, hpvN.2, by decide, by unfold pvN; simp, lt24_mask _, by omega, ?_, ?_⟩
    · have := b4 hc; rw [sq_plus _ hXb1 hXb2 hXlt]; omega
    · have := b4 hc; rw [sq_plus _ hXb1 hXb2 hXlt]; omega
  · rw [hp', hv']
    refine ⟨hpvN.1, hpvN.2, by decide, by unfold pvN; simp, lt24_mask _, by omega, ?_, ?_⟩
    · have := b5 hc; rw [sq_minus _ hXb1 hXb2 hXlt]; omega
    · have := b5 hc; rw [sq_minus _ hXb1 hXb2 hXlt]; omega

/-- `BonusDP.y_step` for a frame's result `r` pushed from the state after the move. -/
theorem y_stepG (i : In) (t r : T) (hr : Push (preM i t) r) (h : VelInv t.s) (b1 : -(2 ^ 22) + 0x1600 ≤ sy t)
    (b2 : sy t ≤ 2 ^ 22 - 0x1600) :
    VelInv r.s ∧ sy (tFall (midOf i t)) ≤ sy t + 0x50F ∧ sy r ≤ sy t + 0x50F ∧ sy t - 0x1600 ≤ sy r := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := midOf_vert i t h
  have hX : sy t - 255 ≤ sy (midOf i t) ∧ sy (midOf i t) ≤ sy t := by
    have hY : Y24 (midOf i t) + t.s.ysub.toNat = Y24 t + (midOf i t).s.ysub.toNat := by
      unfold Y24; rw [m2, m3]; omega
    have hs : (midOf i t).s.ysub.toNat ≤ t.s.ysub.toNat := by
      rcases m4 with m4 | m4 <;> rw [m4]; exact Nat.le_refl _; exact Nat.zero_le _
    have := Y24_lt t; have := Y24_lt (midOf i t); have := t.s.ysub.toNat_lt
    unfold sy at *
    split <;> split <;> omega
  obtain ⟨f1, f2, f3⟩ := tFall_vert (midOf i t) m1 m5 (by omega) (by omega)
  unfold preM at hr
  obtain ⟨-, hvy⟩ := hr
  generalize hF : tFall (midOf i t) = F at f1 f2 f3 hvy ⊢
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hvy
  have e1 : (setPrevA i F).yh = F.yh := rfl
  have e2 : (setPrevA i F).s.ysub = F.s.ysub := rfl
  have e3 : (setPrevA i F).s.y = F.s.y := rfl
  have e4 : (setPrevA i F).s.g = F.s.g := rfl
  have e5 : (setPrevA i F).s.gfall = F.s.gfall := rfl
  have e6 : (setPrevA i F).s.vy = F.s.vy := rfl
  have e7 : (setPrevA i F).s.vf = F.s.vf := rfl
  rw [e1] at v1; rw [e2] at v2; rw [e3] at v3; rw [e4] at v4; rw [e5] at v5; rw [e6, e7] at v6
  refine ⟨?_, by omega, ?_, ?_⟩
  · unfold VelInv at *
    rcases v6 with ⟨w1, w2⟩ | w | w
    · rw [w1, w2, v4, v5]; exact f1
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inr w)
    · rw [v4, v5]; exact velOk_low _ _ _ _ _ _ f1 (Or.inl w)
  all_goals
    have hr : Y24 F - 0xF00 ≤ Y24 r ∧ Y24 r ≤ Y24 F := by
      unfold Y24; rw [v1, v2]
      rcases v3 with w | w <;> rw [w]
      · omega
      · have := and_F0 F.s.y; omega
    have := Y24_lt F; have := Y24_lt r
    unfold sy at *
    split <;> split at f2 <;> split at f3 <;> omega

/-! ## The room's buffers -/

/-- A live buffer of the room: some coins taken, some ceiling bricks bouncing. -/
def RoomBuf (B : Map) : Prop := ∃ m'', Bounce B m'' ∧ CoinSub m'' bonusMap

theorem RoomBuf.geom {B : Map} (h : RoomBuf B) : RoomGeom B := by
  obtain ⟨m'', hb, hc⟩ := h
  exact (roomGeom_bonus.coinSub hc).bounce hb

theorem RoomBuf.tile {B : Map} (h : RoomBuf B) (c r : Nat) (hr : r < 13) :
    B.tile c r = bonusMap.tile c r ∨ B.tile c r = 0 ∨ B.tile c r = 0x23 := by
  obtain ⟨m'', hb, hc⟩ := h
  rcases hb c r hr with e | ⟨-, e⟩
  · rcases hc c r hr with e' | ⟨-, e'⟩
    · exact Or.inl (e.trans e')
    · exact Or.inr (Or.inl (e.trans e'))
  · exact Or.inr (Or.inr e)

theorem RoomBuf.at {B : Map} (h : RoomBuf B) (t : T) (x y : Nat) :
    tileAt B t x y = tileAt bonusMap t x y ∨ tileAt B t x y = 0 ∨ tileAt B t x y = 0x23 := by
  unfold Smb.Movement.tileAt; dsimp only
  split
  · exact Or.inl rfl
  · exact h.tile _ _ (by omega)

theorem RoomBuf.no6C {B : Map} (h : RoomBuf B) (t : T) (x y : Nat) : tileAt B t x y ≠ 0x6C := by
  rcases h.at t x y with e | e | e <;> rw [e]
  · exact tileAt_no6C _ _ _
  · decide
  · decide

theorem RoomBuf.of1F {B : Map} (h : RoomBuf B) (t : T) (x y : Nat) (e : tileAt B t x y = 0x1F) :
    tileAt bonusMap t x y = 0x1F := by
  rcases h.at t x y with e' | e' | e' <;> rw [e'] at e
  · exact e
  · cases e
  · cases e

/-! ## What fires the side pipe, faithfully -/

theorem cFeet_someG (m : Map) (d : Bool) (t t4 : T) (ht : t.s.st ≠ 0) (he : t.evt = 0) (h : cFeet m d t = some t4) :
    t4.pos = t.pos ∧ t4.evt ≠ 1 ∧ (t4.s.st = 0 → t4.s.y = t.s.y &&& 0xF0) := by
  rcases cFeet_cases m d t with h' | h' | h' | ⟨e, he', h'⟩ <;> rw [h'] at h <;> cases h
  · exact ⟨rfl, by rw [he]; decide, fun h => absurd h ht⟩
  · exact ⟨rfl, by show (4 : UInt8) ≠ 1; decide, fun h => absurd h ht⟩
  · refine ⟨rfl, ?_, fun _ => rfl⟩
    rcases he' with rfl | rfl
    · show (3 : UInt8) ≠ 1; decide
    · show t.evt ≠ 1; rw [he]; decide

theorem cSides_evtG {B : Map} (hB : RoomBuf B) (t : T) (h : (cSides B t).evt = 1) :
    t.evt = 1 ∨ (t.s.st = 0 ∧ (tileAt B t 2 0x18 = 0x1F ∨ tileAt B t 0x0D 0x18 = 0x1F)) := by
  unfold cSides at h
  split at h
  · rename_i c hc
    rcases sideHit_evt t c 2 h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · rcases sideTile_some _ _ _ _ hc with rfl | rfl
      · simp at h2
      · rcases h2 with h2 | h2
        · exact absurd h2 (hB.no6C _ _ _)
        · exact Or.inr ⟨h1, Or.inl h2⟩
  · split at h
    · rename_i c hc
      rcases sideHit_evt t c 1 h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · rcases sideTile_some _ _ _ _ hc with rfl | rfl
        · simp at h2
        · rcases h2 with h2 | h2
          · exact absurd h2 (hB.no6C _ _ _)
          · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inl h

/-- **The faithful frame fires the side pipe only from the floor by its mouth** (`BonusDP.event_pos`). -/
theorem event_posF {B : Map} (hB : RoomBuf B) (i : In) (t : T) (he : t.evt = 0) (h : (tStepF B i t).evt = 1) :
    195 ≤ (midOf i t).pixel ∧ (midOf i t).pixel ≤ 221 ∧ (tFall (midOf i t)).yh = 1 ∧ 176 ≤ (tFall (midOf i t)).s.y := by
  unfold tStepF at h
  rw [preT_eq] at h
  unfold preM at h
  generalize hZ : setPrevA i (tFall (midOf i t)) = Z at h
  have hZpos : Z.pos = (midOf i t).pos := by rw [← hZ, setPrevA_pos, tFall_pos]
  have hZyh : Z.yh = (tFall (midOf i t)).yh := by rw [← hZ, setPrevA_yh]
  have hZy : Z.s.y = (tFall (midOf i t)).s.y := by rw [← hZ, setPrevA_y]
  have hZe : Z.evt = 0 := by rw [← hZ, setPrevA_evt, tFall_evt, midOf_evt]; exact he
  rw [collideF_split] at h
  have hc1 : (c1 Z).evt = Z.evt ∧ (c1 Z).pos = Z.pos ∧ (c1 Z).yh = Z.yh ∧ (c1 Z).s.y = Z.s.y ∧ (c1 Z).s.st ≠ 0 := by
    unfold c1; split
    · exact ⟨rfl, rfl, rfl, rfl, by show (2 : UInt8) ≠ 0; decide⟩
    · rename_i hs
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs
      exact ⟨rfl, rfl, rfl, rfl, hs.1⟩
  split at h
  · rw [hc1.1, hZe] at h; cases h
  rename_i hyh
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hyh
  split at h
  · exact absurd (hc1.1.trans hZe ▸ h) (by simp)
  rw [coreF_split] at h
  split at h
  · exact absurd (hc1.1.trans hZe ▸ h) (by simp)
  generalize hW : headCheck B (cColl (c1 Z)) = W at h
  have hW' := headCheck_evt B (cColl (c1 Z))
  rw [hW] at hW'
  obtain ⟨hWe, hWpos, hWy, hWst⟩ := hW'
  have hWe0 : W.evt = 0 := by rw [hWe]; exact hc1.1.trans hZe
  have hWst0 : W.s.st ≠ 0 := by rw [hWst]; exact hc1.2.2.2.2
  split at h
  · rw [hWe0] at h; cases h
  unfold cAfter at h
  split at h
  · rw [impede_evt, hWe0] at h; cases h
  rename_i t4 h4
  obtain ⟨h4pos, h4e, h4st⟩ := cFeet_someG _ _ W t4 hWst0 hWe0 h4
  split at h
  · rename_i h44; simp only [beq_iff_eq] at h44; rw [h44] at h; cases h
  rcases cSides_evtG hB t4 h with h | ⟨hst, htile⟩
  · exact absurd h h4e
  have hy4 := h4st hst
  have hp : t4.pos = (midOf i t).pos := by
    rw [h4pos, hWpos, show (cColl (c1 Z)).pos = (c1 Z).pos from rfl, hc1.2.1, hZpos]
  have hpix : t4.pixel = (midOf i t).pixel := by simp only [T.pixel, hp]
  have hyZ : t4.s.y = Z.s.y &&& 0xF0 := by
    rw [hy4, hWy, show (cColl (c1 Z)).s.y = (c1 Z).s.y from rfl, hc1.2.2.2.1]
  rcases htile with ht | ht <;> obtain ⟨hcol, hrow⟩ := tileAt_1F _ _ _ (hB.of1F _ _ _ ht) <;> rw [hyZ, hZy] at hrow <;>
    rw [hpix] at hcol
  all_goals exact ⟨by omega, by omega, by rw [← hZyh, ← hc1.2.2.1]; exact hyh, row10 _ hrow⟩

/-! ## Runs of the faithful step -/

/-- Row-7 coins only go. -/
def CoinMono (B' B : Map) : Prop := ∀ col, coinT (B'.tile col 7) = true → coinT (B.tile col 7) = true

/-- The coin the faithful collision takes, as `(column, row)`, from the state it sees (`collideF`'s `coreF`: the
head first, then the feet, then the side probes in `sideWindow`). Each pair tests the right cell only under an empty left cell. -/
def takeCell (B : Map) (p : T) : Option (Nat × Nat) :=
  if p.yh != 1 || p.s.y ≥ 0xCF then none
  else if p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12) then some ((p.pixel + 8) / 16, rowN p.s.y 0x12 / 16)
  else if coinT (tileAt B p 3 0x20) then some ((p.pixel + 3) / 16, rowN p.s.y 0x20 / 16)
  else if tileAt B p 3 0x20 == 0 && coinT (tileAt B p 0x0C 0x20) then some ((p.pixel + 0x0C) / 16, rowN p.s.y 0x20 / 16)
  else if sideWindow p.s.y p.s.vy p.pixel then
    if coinT (tileAt B p 2 0x18) then some ((p.pixel + 2) / 16, 7)
    else if tileAt B p 2 0x18 == 0 && coinT (tileAt B p 13 0x18) then some ((p.pixel + 13) / 16, 7)
    else none
  else none

/-- A row-7 coin the collision takes is gone afterwards. -/
def CoinGone (B : Map) (p : T) (B' : Map) : Prop := ∀ col, takeCell B p = some (col, 7) → coinT (B'.tile col 7) = false

/-- A frame's room facts: the buffer is the room's, with the bounce timer's fact for the frame. -/
def RoomStep (B : Map) (x : In) (t : T) : Prop := ∃ m'', Bounce B m'' ∧ CoinSub m'' bonusMap ∧ HeadOk B m'' (preT x t)

theorem RoomStep.buf {B : Map} {x : In} {t : T} (h : RoomStep B x t) : RoomBuf B := by
  obtain ⟨m'', hb, hc, -⟩ := h; exact ⟨m'', hb, hc⟩

/-- Some run of at most `n` ticks fires the side pipe: stills (coins may go), and faithful frames on room buffers
that fire nothing before the last. -/
def FCanFire : Nat → T → Map → Prop
  | 0, _, _ => False
  | n + 1, t, B =>
    (∃ B', CoinMono B' B ∧ FCanFire n t B') ∨
    ∃ x, RoomStep B x t ∧ ((tStepF B x t).evt = 1 ∨
      ((tStepF B x t).evt = 0 ∧ ∃ B', CoinMono B' B ∧ CoinGone B (preT x t) B' ∧ FCanFire n (tStepF B x t) B'))

theorem coinMono_refl (B : Map) : CoinMono B B := fun _ h => h

theorem fCanFire_succ {n : Nat} {t : T} {B : Map} (h : FCanFire n t B) : FCanFire (n + 1) t B :=
  Or.inl ⟨B, coinMono_refl B, h⟩

theorem fCanFire_le {n m : Nat} (h : n ≤ m) {t : T} {B : Map} (hc : FCanFire n t B) : FCanFire m t B := by
  induction h with
  | refl => exact hc
  | step _ ih => exact fCanFire_succ ih

/-! ## The ramp and the fall, faithfully -/

theorem rampGo_succ (c n : Nat) : rampOf.go c n ≤ rampOf.go c (n + 1) := by
  induction n generalizing c with
  | zero => simp [rampOf.go]
  | succ n ih =>
    simp only [rampOf.go]
    have := ih (min (c + 2) 40)
    simp only [rampOf.go] at this
    omega

/-- `BonusDP.x_claim` for faithful runs. -/
theorem x_claimF (n : Nat) : ∀ (t : T) (B : Map), t.evt = 0 → speedOk t.s.v = true → t.pos.toNat < 2 ^ 24 →
    -(2 ^ 22) + 640 * n ≤ sq t.pos → sq t.pos ≤ 2 ^ 22 - 640 * n → FCanFire n t B →
    (need : Int) ≤ sq t.pos + rampOf.go (pvN t.s.v) n := by
  induction n with
  | zero => intro t _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro t B he hv hp h1 h2 hc
    rcases hc with ⟨B', -, hc⟩ | ⟨x, hrs, hx⟩
    · have := ih t B' he hv hp (by omega) (by omega) hc
      have := rampGo_succ (pvN t.s.v) n
      omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := x_stepG x t _ (tStepF_push B x t) hv hp (by omega) (by omega)
    have hgo : rampOf.go (pvN t.s.v) (n + 1) =
        max (min (pvN t.s.v + 2) 40 * 16) 256 + rampOf.go (min (pvN t.s.v + 2) 40) n := rfl
    rw [hgo]
    rcases hx with hx | ⟨hx0, B', -, -, hx⟩
    · obtain ⟨e1, e2, _, _⟩ := event_posF hrs.buf x t he hx
      obtain ⟨p1, p2⟩ := pixel_pos _ e1 e2
      have : sq (midOf x t).pos = (midOf x t).pos.toNat := by unfold sq; split <;> omega
      have := go_mono n 0 (min (pvN t.s.v + 2) 40) (Nat.zero_le _)
      unfold need; omega
    · have := ih _ B' hx0 a3 a5 (by omega) (by omega) hx
      have := go_mono n (pvN (tStepF B x t).s.v) (min (pvN t.s.v + 2) 40) (by omega)
      omega

/-- `BonusDP.y_claim` for faithful runs. -/
theorem y_claimF (n : Nat) : ∀ (t : T) (B : Map), t.evt = 0 → VelInv t.s →
    -(2 ^ 22) + 0x1600 * n ≤ sy t → sy t ≤ 2 ^ 22 - 0x1600 * n → FCanFire n t B →
    (0x1B000 : Int) ≤ sy t + vcap * n := by
  induction n with
  | zero => intro t _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro t B he hv h1 h2 hc
    rcases hc with ⟨B', -, hc⟩ | ⟨x, hrs, hx⟩
    · have := ih t B' he hv (by omega) (by omega) hc
      unfold vcap at *; omega
    obtain ⟨a1, a2, a3, a4⟩ := y_stepG x t _ (tStepF_push B x t) hv (by omega) (by omega)
    unfold vcap at *
    rcases hx with hx | ⟨hx0, B', -, -, hx⟩
    · obtain ⟨-, -, e3, e4⟩ := event_posF hrs.buf x t he hx
      have : (0x1B000 : Int) ≤ sy (tFall (midOf x t)) := by
        unfold sy Y24
        rw [e3]
        have := UInt8.le_iff_toNat_le.mp e4
        have := (tFall (midOf x t)).s.y.toNat_lt; have := (tFall (midOf x t)).s.ysub.toNat_lt
        simp only [show (1 : UInt8).toNat = 1 from rfl, show (176 : UInt8).toNat = 176 from rfl] at *
        split <;> omega
      omega
    · have := ih _ B' hx0 a1 (by omega) (by omega) hx
      unfold vcap at this
      omega

theorem xPruned_deadF (rem : Nat) (hrem : rem ≤ 110) (r : T) (phi : UInt8) (h : xPruned (rampRow rem) r phi = true)
    (t : T) (hk : keyOf t = keyOf r) (hp : t.pos.toUInt8 ≤ phi) (hg : Good t) (B : Map) : ¬ FCanFire rem t B := by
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
  have := x_claimF rem t B g1 g2 g4 (by omega) (by omega) hc
  rw [hsq, k1] at this
  have hr : rampOf r.s.v rem = rampOf.go (pvN r.s.v) rem := rfl
  rw [← hr] at this
  unfold need at *
  omega

theorem yPruned_deadF (rem : Nat) (hrem : rem ≤ 110) (r : T) (h : yPruned rem r = true)
    (t : T) (hk : keyOf t = keyOf r) (hg : Good t) (B : Map) : ¬ FCanFire rem t B := by
  intro hc
  obtain ⟨-, k2, k3, k4, -⟩ := keyOf_fields hk
  unfold yPruned at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hY : Y24 t = 65536 + r.s.y.toNat * 256 + r.s.ysub.toNat := by
    unfold Y24; rw [k2, k3, k4, h1]; rfl
  have hsy : sy t = Y24 t := by unfold sy; have := r.s.y.toNat_lt; have := r.s.ysub.toNat_lt; split <;> omega
  obtain ⟨g1, -, g3, -⟩ := hg
  have := y_claimF rem t B g1 g3 (by omega) (by omega) hc
  unfold vcap at *
  omega

end Smb.Goal.BonusFaithDP

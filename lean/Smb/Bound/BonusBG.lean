import Smb.Routine.BonusBufSub

/-! Pure faithful collision and geometry from old Routine/BonusBG. -/
namespace Smb.Routine.BonusBG
open Smb.Movement Smb.Goal.BonusRoom
open Smb.Routine.BonusMapKeep (CoinSub body collide_split feetV feetV_C feetC sides act act_zc act_right cOf sideV coin_cases
  bonusMap_oob)
open Smb.Routine.BonusBufSub (Bounce Bnc HeadOk preT tStep_pre tStep_room)

/-- From the head check on, with the early returns. -/
def coreF (m : Map) (down : Bool) (t2 : T) : T :=
  if t2.s.y ≥ 0x10 && coinT (tileAt m t2 8 0x12) then t2 else
  let t3 := headCheck m t2
  if coinT (tileAt m t3 3 0x20) || (tileAt m t3 3 0x20 == 0 && coinT (tileAt m t3 0x0C 0x20)) then t3 else
  body m down t3

/-- `PlayerBGCollision` for small Mario with the ROM's early returns on a coin: after a head coin nothing else runs,
after a foot coin the side check doesn't run. -/
def collideF (m : Map) (down : Bool) (t0 : T) : T :=
  let t1 : T := if t0.s.st == 0 || t0.s.st == 3 then { t0 with s := { t0.s with st := 2 } } else t0
  if t1.yh != 1 then t1 else
  let t2 : T := { t1 with coll := 0xFF }
  if t2.s.y ≥ 0xCF then t2 else coreF m down t2

/-- The row offset `tileAt` computes for a sensor `a` pixels below `Y`. -/
def rowNat (n a : Nat) : Nat := (((n + a) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF
def rowN (y : UInt8) (a : Nat) : Nat := rowNat y.toNat a

/-- The room's shape near its coins. -/
def RoomGeom (m : Map) : Prop :=
  (∀ col row, row < 13 → coinT (m.tile col row) = true → 4 ≤ col ∧ col ≤ 10 ∧ (row = 3 ∨ row = 5 ∨ row = 7)) ∧
  (∀ col row, 3 ≤ col → col ≤ 11 → 2 ≤ row → row ≤ 7 → m.tile col row = 0 ∨ coinT (m.tile col row) = true)

/-! ## Rows: by cases on `Y` -/

set_option maxRecDepth 100000 in
theorem rows_head' : ∀ n, n < 256 → rowNat n 0x12 < 0xD0 → (rowNat n 0x12 / 16 = 3 ∨ rowNat n 0x12 / 16 = 5) →
    (rowNat n 0x20 < 0xD0 ∧ 2 ≤ rowNat n 0x20 / 16 ∧ rowNat n 0x20 / 16 ≤ 7) ∧
    (rowNat n 0x18 < 0xD0 ∧ 2 ≤ rowNat n 0x18 / 16 ∧ rowNat n 0x18 / 16 ≤ 7) := by
  decide

set_option maxRecDepth 100000 in
theorem rows_feet' : ∀ n, n < 256 → rowNat n 0x20 < 0xD0 →
    (rowNat n 0x20 / 16 = 3 ∨ rowNat n 0x20 / 16 = 5 ∨ rowNat n 0x20 / 16 = 7) →
    (rowNat n 0x18 < 0xD0 ∧ 2 ≤ rowNat n 0x18 / 16 ∧ rowNat n 0x18 / 16 ≤ 7) := by
  decide

theorem rows_head (y : UInt8) : rowN y 0x12 < 0xD0 → (rowN y 0x12 / 16 = 3 ∨ rowN y 0x12 / 16 = 5) →
    (rowN y 0x20 < 0xD0 ∧ 2 ≤ rowN y 0x20 / 16 ∧ rowN y 0x20 / 16 ≤ 7) ∧
    (rowN y 0x18 < 0xD0 ∧ 2 ≤ rowN y 0x18 / 16 ∧ rowN y 0x18 / 16 ≤ 7) :=
  rows_head' y.toNat (UInt8.toNat_lt y)

theorem rows_feet (y : UInt8) : rowN y 0x20 < 0xD0 →
    (rowN y 0x20 / 16 = 3 ∨ rowN y 0x20 / 16 = 5 ∨ rowN y 0x20 / 16 = 7) →
    (rowN y 0x18 < 0xD0 ∧ 2 ≤ rowN y 0x18 / 16 ∧ rowN y 0x18 / 16 ≤ 7) :=
  rows_feet' y.toNat (UInt8.toNat_lt y)

/-! ## Probes near a coin read air or a coin -/

theorem tileAt_eq (m : Map) (t : T) (x a : Nat) :
    tileAt m t x a = if rowN t.s.y a ≥ 0xD0 then 0 else m.tile ((t.pixel + x) / 16) (rowN t.s.y a / 16) := rfl

/-- A coin found by a sensor: where it is. -/
theorem coin_at {m : Map} (hg : RoomGeom m) {t : T} {x a : Nat} (hc : coinT (tileAt m t x a) = true) :
    rowN t.s.y a < 0xD0 ∧ 4 ≤ (t.pixel + x) / 16 ∧ (t.pixel + x) / 16 ≤ 10 ∧
      (rowN t.s.y a / 16 = 3 ∨ rowN t.s.y a / 16 = 5 ∨ rowN t.s.y a / 16 = 7) := by
  rw [tileAt_eq] at hc
  split at hc
  · exact absurd hc (by decide)
  · rename_i hr
    have hr' : rowN t.s.y a < 0xD0 := by omega
    obtain ⟨h1, h2, h3⟩ := hg.1 _ _ (by omega) hc
    exact ⟨hr', h1, h2, h3⟩

/-- A sensor within one column of a coin's, in rows 2–7: air or a coin. -/
theorem near_zc {m : Map} (hg : RoomGeom m) (t : T) (x x' a : Nat) (hc4 : 4 ≤ (t.pixel + x) / 16)
    (hc10 : (t.pixel + x) / 16 ≤ 10) (hx : x' ≤ x + 15) (hx' : x ≤ x' + 15)
    (hr : rowN t.s.y a < 0xD0 ∧ 2 ≤ rowN t.s.y a / 16 ∧ rowN t.s.y a / 16 ≤ 7) :
    tileAt m t x' a = 0 ∨ coinT (tileAt m t x' a) = true := by
  rw [tileAt_eq]
  have hn : ¬ (rowN t.s.y a ≥ 0xD0) := by omega
  simp only [hn, ite_false]
  exact hg.2 _ _ (by omega) (by omega) hr.2.1 hr.2.2

/-- Sides that read air or coins change nothing. -/
theorem sides_zc (t : T) (L R : UInt8) (hL : L = 0 ∨ coinT L = true) (hR : R = 0 ∨ coinT R = true) :
    sides t L R = t := by
  unfold sides
  rw [act_right t R hR]
  rcases act_zc t L 2 t hL with h | h <;> exact h

theorem cOf_zc (l r : UInt8) (hl : l = 0 ∨ coinT l = true) (hr : r = 0 ∨ coinT r = true) : cOf l r = 0 := by
  rcases hl with rfl | hl
  · rcases hr with rfl | hr
    · decide
    · rcases coin_cases hr with rfl | rfl <;> decide
  · simp [cOf, hl]

/-- A body whose feet and sides read air or coins changes nothing. -/
theorem body_zc (m : Map) (d : Bool) (t : T)
    (hl : tileAt m t 3 0x20 = 0 ∨ coinT (tileAt m t 3 0x20) = true)
    (hr : tileAt m t 0x0C 0x20 = 0 ∨ coinT (tileAt m t 0x0C 0x20) = true)
    (hL : tileAt m t 2 0x18 = 0 ∨ coinT (tileAt m t 2 0x18) = true)
    (hR : tileAt m t 0x0D 0x18 = 0 ∨ coinT (tileAt m t 0x0D 0x18) = true) :
    body m d t = t := by
  unfold body
  have hf : feetV d t (tileAt m t 3 0x20) (tileAt m t 0x0C 0x20) = some t := by
    rw [feetV_C, cOf_zc _ _ hl hr]
    simp [feetC]
  rw [hf]
  simp only
  rw [sides_zc t _ _ hL hR]
  split <;> rfl

/-- A body after a foot coin: the sides read air or coins. -/
theorem body_feetCoin (m : Map) (d : Bool) (t : T)
    (hf : (coinT (tileAt m t 3 0x20) || (tileAt m t 3 0x20 == 0 && coinT (tileAt m t 0x0C 0x20))) = true)
    (hL : tileAt m t 2 0x18 = 0 ∨ coinT (tileAt m t 2 0x18) = true)
    (hR : tileAt m t 0x0D 0x18 = 0 ∨ coinT (tileAt m t 0x0D 0x18) = true) :
    body m d t = t := by
  unfold body
  have hfe : feetV d t (tileAt m t 3 0x20) (tileAt m t 0x0C 0x20) = some t := by
    have hc : cOf (tileAt m t 3 0x20) (tileAt m t 0x0C 0x20) = 0 := by simp only [cOf, hf, ite_true]
    rw [feetV_C, hc]
    simp [feetC]
  rw [hfe]
  simp only
  rw [sides_zc t _ _ hL hR]
  split <;> rfl

/-- The head isn't at a coin in row 7 (where the feet would be at the block). -/
def HeadNot7 (m : Map) (t : T) : Prop :=
  t.s.y ≥ 0x10 → coinT (tileAt m t 8 0x12) = true → rowN t.s.y 0x12 / 16 ≠ 7

theorem headCheck_coin (m : Map) (t : T) (hc : coinT (tileAt m t 8 0x12) = true) : headCheck m t = t := by
  unfold headCheck
  simp [hc]

theorem tileAt_congr (m : Map) {t t' : T} (hp : t'.pos = t.pos) (hy : t'.s.y = t.s.y) (x a : Nat) :
    tileAt m t' x a = tileAt m t x a := by
  unfold tileAt T.pixel; rw [hp, hy]

theorem headCheck_pos (m : Map) (t : T) : (headCheck m t).pos = t.pos ∧ (headCheck m t).s.y = t.s.y := by
  unfold headCheck
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem coreF_eq {m : Map} (hg : RoomGeom m) (d : Bool) (t2 : T) (h7 : HeadNot7 m t2) :
    coreF m d t2 = body m d (headCheck m t2) := by
  unfold coreF
  split
  · -- a head coin: the ROM stops; the model's head check, feet and sides do nothing
    rename_i hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨hy10, hc⟩ := hh
    rw [headCheck_coin m t2 hc]
    obtain ⟨hr, hc4, hc10, hrow⟩ := coin_at hg hc
    have h35 : rowN t2.s.y 0x12 / 16 = 3 ∨ rowN t2.s.y 0x12 / 16 = 5 := by
      have := h7 hy10 hc; omega
    obtain ⟨hf, hs⟩ := rows_head t2.s.y hr h35
    symm
    exact body_zc m d t2 (near_zc hg t2 8 3 _ hc4 hc10 (by omega) (by omega) hf)
      (near_zc hg t2 8 0x0C _ hc4 hc10 (by omega) (by omega) hf)
      (near_zc hg t2 8 2 _ hc4 hc10 (by omega) (by omega) hs)
      (near_zc hg t2 8 0x0D _ hc4 hc10 (by omega) (by omega) hs)
  · dsimp only
    generalize headCheck m t2 = t3
    split
    · -- a foot coin: the ROM stops; the model's sides do nothing
      rename_i hf
      have hl3 : (coinT (tileAt m t3 3 0x20) = true) ∨ (coinT (tileAt m t3 0x0C 0x20) = true) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with h | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
      symm
      refine body_feetCoin m d t3 hf ?_ ?_
      all_goals
        rcases hl3 with hc | hc
        · obtain ⟨hr, hc4, hc10, hrow⟩ := coin_at hg hc
          have hs := rows_feet t3.s.y hr hrow
          first
            | exact near_zc hg t3 3 2 _ hc4 hc10 (by omega) (by omega) hs
            | exact near_zc hg t3 3 0x0D _ hc4 hc10 (by omega) (by omega) hs
        · obtain ⟨hr, hc4, hc10, hrow⟩ := coin_at hg hc
          have hs := rows_feet t3.s.y hr hrow
          first
            | exact near_zc hg t3 0x0C 2 _ hc4 hc10 (by omega) (by omega) hs
            | exact near_zc hg t3 0x0C 0x0D _ hc4 hc10 (by omega) (by omega) hs
    · rfl

theorem headNot7_congr {m : Map} {t t' : T} (h : HeadNot7 m t) (hp : t'.pos = t.pos) (hy : t'.s.y = t.s.y) :
    HeadNot7 m t' := by
  unfold HeadNot7 at *
  rw [tileAt_congr m hp hy, hy]; exact h

/-- **The faithful collision is the model's** on a room-shaped map, unless the head is at a row-7 coin. -/
theorem collideF_eq_collide {m : Map} (hg : RoomGeom m) (d : Bool) (t0 : T) (h7 : HeadNot7 m t0) :
    collideF m d t0 = collide m d t0 := by
  rw [collide_split]
  unfold collideF
  dsimp only
  refine ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => ?_))
  exact coreF_eq hg d _ (headNot7_congr h7 (by split <;> rfl) (by split <;> rfl))

/-! ## The room keeps its shape -/

theorem roomGeom_check : (List.range 32).all (fun c => (List.range 13).all fun r =>
    (!coinT (bonusMap.tile c r) || (4 ≤ c && c ≤ 10 && (r == 3 || r == 5 || r == 7))) &&
    (!(3 ≤ c && c ≤ 11 && 2 ≤ r && r ≤ 7) || (bonusMap.tile c r == 0 || coinT (bonusMap.tile c r)))) = true := by
  native_decide

theorem roomGeom_bonus : RoomGeom bonusMap := by
  have hall : ∀ c r, c < 32 → r < 13 → _ := fun c r hc hr =>
    List.all_eq_true.mp (List.all_eq_true.mp roomGeom_check c (List.mem_range.mpr hc)) r (List.mem_range.mpr hr)
  refine ⟨fun col row hr hc => ?_, fun col row h3 h11 h2 h7 => ?_⟩
  · rcases Nat.lt_or_ge col 32 with hcol | hcol
    · have := hall col row hcol hr
      simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, or_assoc.mp this.1.2⟩
    · rw [bonusMap_oob col row hcol hr] at hc; exact absurd hc (by decide)
  · have := hall col row (by omega) (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at this
    rcases this.2 with h | h
    · simp_all
    · exact h

theorem RoomGeom.coinSub {m' m : Map} (hg : RoomGeom m) (h : CoinSub m' m) : RoomGeom m' := by
  refine ⟨fun col row hr hc => ?_, fun col row h3 h11 h2 h7 => ?_⟩
  · rcases h col row hr with e | ⟨-, e⟩
    · rw [e] at hc; exact hg.1 col row hr hc
    · rw [e] at hc; exact absurd hc (by decide)
  · rcases h col row (by omega) with e | ⟨-, e⟩
    · rw [e]; exact hg.2 col row h3 h11 h2 h7
    · exact Or.inl e

theorem RoomGeom.bounce {m' m : Map} (hg : RoomGeom m) (h : Bounce m' m) : RoomGeom m' := by
  refine ⟨fun col row hr hc => ?_, fun col row h3 h11 h2 h7 => ?_⟩
  · rcases h col row hr with e | ⟨-, e⟩
    · rw [e] at hc; exact hg.1 col row hr hc
    · rw [e] at hc; exact absurd hc (by decide)
  · rcases h col row (by omega) with e | ⟨e1, e⟩
    · rw [e]; exact hg.2 col row h3 h11 h2 h7
    · rcases hg.2 col row h3 h11 h2 h7 with h0 | hc
      · rw [h0] at e1; exact absurd e1 (by decide)
      · rw [e1] at hc; exact absurd hc (by decide)

/-- **The room's buffer**: coins taken and ceiling bricks bouncing, the faithful collision is the model's, unless the
head is at a row-7 coin. -/
theorem collideF_room {m' m'' : Map} (hb : Bounce m' m'') (hc : CoinSub m'' bonusMap) (d : Bool) (t0 : T)
    (h7 : HeadNot7 m' t0) : collideF m' d t0 = collide m' d t0 :=
  collideF_eq_collide ((roomGeom_bonus.coinSub hc).bounce hb) d t0 h7

/-- The faithful step: `tStep` with `collideF`. -/
def tStepF (m : Map) (i : In) (t : T) : T := collideF m i.down (preT i t)

/-- **The faithful step on the room's buffer is the model's step on `bonusMap`**, given the bounce timer's fact
(`HeadOk`, as in `tStep_room`) and that the head isn't at a row-7 coin. -/
theorem tStepF_room {m' m'' : Map} (hb : Bounce m' m'') (hc : CoinSub m'' bonusMap) (x : In) (t : T)
    (hh : HeadOk m' m'' (preT x t)) (h7 : HeadNot7 m' (preT x t)) : tStepF m' x t = tStep bonusMap x t := by
  unfold tStepF
  rw [collideF_room hb hc _ _ h7, ← tStep_pre, tStep_room hb hc x t hh]

end Smb.Routine.BonusBG

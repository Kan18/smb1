import Smb.Bound.BonusRoom

/-!
# Taking coins doesn't change the terrain model in the bonus room

In the bonus room the block buffer only ever loses coins: a coin (`$C2`) becomes empty (`$00`). `tStep` on the
buffer as it then is gives the same step as on `bonusMap`:

* the head sensor treats a coin like nothing;
* a foot or side sensor pair reads two tiles in the same row, in the same column or the next one. A coin on the left
  ends the pair's test (the feet find nothing, the side check stops) where nothing on the left goes on to the right
  tile. In `bonusMap` no coin has a tile beside it on the right that isn't empty or a coin (`coinNext`), so the right
  tile does nothing either.

`tStep_coinSub` says this for any map `m` with that property and any `m'` that is `m` with some coins removed.
`tStep_bonus` is the instance for `bonusMap`.
-/

namespace Smb.Routine.BonusMapKeep
open Smb.Movement Smb.Goal.BonusRoom

/-- `m'` is `m` with some coins taken. -/
def CoinSub (m' m : Map) : Prop :=
  ∀ col row, row < 13 → m'.tile col row = m.tile col row ∨ (coinT (m.tile col row) = true ∧ m'.tile col row = 0)

/-- Right of a coin there is nothing or a coin. -/
def CoinNext (m : Map) : Prop :=
  ∀ col row, row < 13 → coinT (m.tile col row) = true → m.tile (col + 1) row = 0 ∨ coinT (m.tile (col + 1) row) = true

/-- A tile and what's left of it. -/
def Rel (a' a : UInt8) : Prop := a' = a ∨ (coinT a = true ∧ a' = 0)

theorem tileAt_rel {m' m : Map} (h : CoinSub m' m) (t : T) (x y : Nat) : Rel (tileAt m' t x y) (tileAt m t x y) := by
  unfold tileAt
  simp only
  split
  · exact Or.inl rfl
  · rename_i hr
    apply h
    omega

theorem tileAt_next {m : Map} (h : CoinNext m) (t : T) (x1 x2 y : Nat) (h12 : x1 ≤ x2) (h21 : x2 ≤ x1 + 15)
    (hc : coinT (tileAt m t x1 y) = true) : tileAt m t x2 y = 0 ∨ coinT (tileAt m t x2 y) = true := by
  unfold tileAt at *
  simp only at *
  split
  · exact Or.inl rfl
  · rename_i hr
    simp only [hr, ite_false] at hc
    have hcol : (t.pixel + x2) / 16 = (t.pixel + x1) / 16 ∨ (t.pixel + x2) / 16 = (t.pixel + x1) / 16 + 1 := by omega
    rcases hcol with e | e
    · rw [e]; exact Or.inr hc
    · rw [e]; exact h _ _ (by omega) hc

theorem coinT_zero : coinT 0 = false := by decide

/-! ## The head -/

theorem headCheck_eq {m' m : Map} (h : CoinSub m' m) (t : T) : headCheck m' t = headCheck m t := by
  unfold headCheck
  rcases tileAt_rel h t 8 0x12 with e | ⟨hc, e⟩
  · rw [e]
  · rw [e]
    simp [hc, coinT_zero]

/-! ## The side check -/

/-- The side check's result from the two pairs' tiles. -/
def sideV (t : T) (c : UInt8) : Option UInt8 :=
  if t.s.y < 0x20 then
    if t.s.y < 8 then none else
    if t.s.y ≥ 0xD0 then some 0xFF else
    if c != 0 then some c else none
  else if t.s.y ≥ 0xE4 then some 0xFF
  else
    if c != 0 && c != 0x1C && c != 0x6B then some c
    else if c != 0 && climbT c then some c
    else if t.s.y ≥ 0xD0 then some 0xFF
    else if c != 0 then some c else none

theorem sideTile_v (m : Map) (t : T) (x : Nat) : Smb.Movement.sideTile m t x = sideV t (tileAt m t x 0x18) := by
  unfold Smb.Movement.sideTile sideV
  rfl

/-- One pair: its tile acts, or the check goes on to `K`. -/
def act (t : T) (c d : UInt8) (K : T) : T :=
  match sideV t c with
  | some x => sideHit t x d
  | none => K

def sides (t : T) (L R : UInt8) : T := act t L 2 (act t R 1 t)

theorem climb_C2 : climbT 0xC2 = false := by decide
theorem climb_C3 : climbT 0xC3 = false := by decide
theorem coin_C2 : coinT 0xC2 = true := by decide
theorem coin_C3 : coinT 0xC3 = true := by decide

theorem sideHit_FF (t : T) (d : UInt8) : sideHit t 0xFF d = t := by simp [sideHit]
theorem sideHit_C2 (t : T) (d : UInt8) : sideHit t 0xC2 d = t := by simp [sideHit, climb_C2, coin_C2]
theorem sideHit_C3 (t : T) (d : UInt8) : sideHit t 0xC3 d = t := by simp [sideHit, climb_C3, coin_C3]

/-- Nothing or a coin: the pair stops the check without acting, or passes it on. -/
theorem act_zc (t : T) (c d : UInt8) (K : T) (hc : c = 0 ∨ coinT c = true) : act t c d K = t ∨ act t c d K = K := by
  have h3 : c = 0 ∨ c = 0xC2 ∨ c = 0xC3 := by
    rcases hc with h | h
    · exact Or.inl h
    · right; simpa [coinT] using h
  rcases h3 with rfl | rfl | rfl <;> unfold act sideV <;>
    by_cases h1 : t.s.y < 32 <;> by_cases h2 : t.s.y < 8 <;> by_cases h4 : t.s.y ≥ 208 <;> by_cases h5 : t.s.y ≥ 228 <;>
    simp [h1, h2, h4, h5, sideHit_FF, sideHit_C2, sideHit_C3]

theorem act_right (t : T) (R : UInt8) (hR : R = 0 ∨ coinT R = true) : act t R 1 t = t := by
  rcases act_zc t R 1 t hR with h | h <;> exact h

theorem sides_eq (t : T) (L' L R' R : UInt8) (hL : Rel L' L) (hR : Rel R' R)
    (hP : coinT L = true → R = 0 ∨ coinT R = true) : sides t L' R' = sides t L R := by
  unfold sides
  rcases hL with rfl | ⟨hc, rfl⟩
  · rcases hR with rfl | ⟨hrc, rfl⟩
    · rfl
    · rw [act_right t 0 (Or.inl rfl), act_right t R (Or.inr hrc)]
  · have hR' : R' = 0 ∨ coinT R' = true := by
      rcases hR with rfl | ⟨_, rfl⟩
      · exact hP hc
      · exact Or.inl rfl
    rw [act_right t R' hR', act_right t R (hP hc)]
    have e1 := act_zc t 0 2 t (Or.inl rfl)
    have e2 := act_zc t L 2 t (Or.inr hc)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2]

/-! ## The feet -/

/-- `collide`'s feet test, from the two tiles. -/
def feetV (down : Bool) (t3 : T) (l r : UInt8) : Option T :=
  let c : UInt8 := if coinT l || (l == 0 && coinT r) then 0 else if l != 0 then l else r
  if c != 0 && !climbT c && t3.s.vy < 0x80 then
    if c == 0xC5 then some { t3 with evt := 4 }
    else if c != 0x5F && c != 0x60 then
      if t3.s.y &&& 15 < 5 then
        let e : UInt8 := if down && r == 0x11 && l == 0x10 then 3 else t3.evt
        some { t3 with evt := e, s := { t3.s with y := (t3.s.y &&& 0xF0), vy := 0, vf := 0, st := 0 } }
      else none
    else some t3
  else some t3

/-- The tile the feet test uses. -/
def cOf (l r : UInt8) : UInt8 := if coinT l || (l == 0 && coinT r) then 0 else if l != 0 then l else r

/-- `feetV` from that tile and the down-pipe test. -/
def feetC (t3 : T) (c : UInt8) (b : Bool) : Option T :=
  if c != 0 && !climbT c && t3.s.vy < 0x80 then
    if c == 0xC5 then some { t3 with evt := 4 }
    else if c != 0x5F && c != 0x60 then
      if t3.s.y &&& 15 < 5 then
        let e : UInt8 := if b then 3 else t3.evt
        some { t3 with evt := e, s := { t3.s with y := (t3.s.y &&& 0xF0), vy := 0, vf := 0, st := 0 } }
      else none
    else some t3
  else some t3

theorem feetV_C (down : Bool) (t3 : T) (l r : UInt8) :
    feetV down t3 l r = feetC t3 (cOf l r) (down && r == 0x11 && l == 0x10) := rfl

theorem coin_cases {c : UInt8} (h : coinT c = true) : c = 0xC2 ∨ c = 0xC3 := by simpa [coinT] using h

theorem cOf_coin {l : UInt8} (r : UInt8) (h : coinT l = true) : cOf l r = 0 := by simp [cOf, h]

theorem cOf_eq (l' l r' r : UInt8) (hl : Rel l' l) (hr : Rel r' r)
    (hP : coinT l = true → r = 0 ∨ coinT r = true) : cOf l' r' = cOf l r := by
  rcases hl with rfl | ⟨hc, rfl⟩
  · rcases hr with rfl | ⟨hrc, rfl⟩
    · rfl
    · by_cases h1 : coinT l' = true
      · rw [cOf_coin _ h1, cOf_coin _ h1]
      · by_cases h0 : l' = 0
        · subst h0; rcases coin_cases hrc with rfl | rfl <;> decide
        · have h1' : coinT l' = false := by simpa using h1
          have hb : (l' == 0) = false := by simp [h0]
          have hn : (l' != 0) = true := by simp [h0]
          simp [cOf, h1', hb, hn]
  · have hr' : r' = 0 ∨ coinT r' = true := by
      rcases hr with rfl | ⟨_, rfl⟩
      · exact hP hc
      · exact Or.inl rfl
    rw [cOf_coin _ hc]
    rcases hr' with rfl | hrc'
    · decide
    · rcases coin_cases hrc' with rfl | rfl <;> decide

theorem eq11 (r' r : UInt8) (hr : Rel r' r) : (r' == 0x11) = (r == 0x11) := by
  rcases hr with rfl | ⟨hc, rfl⟩
  · rfl
  · rcases coin_cases hc with rfl | rfl <;> rfl

theorem eq10 (l' l : UInt8) (hl : Rel l' l) : (l' == 0x10) = (l == 0x10) := by
  rcases hl with rfl | ⟨hc, rfl⟩
  · rfl
  · rcases coin_cases hc with rfl | rfl <;> rfl

theorem feetV_eq (down : Bool) (t3 : T) (l' l r' r : UInt8) (hl : Rel l' l) (hr : Rel r' r)
    (hP : coinT l = true → r = 0 ∨ coinT r = true) : feetV down t3 l' r' = feetV down t3 l r := by
  rw [feetV_C, feetV_C, cOf_eq l' l r' r hl hr hP, eq11 r' r hr, eq10 l' l hl]

/-! ## The whole collision and step -/

/-- `collide` after the head check. -/
def body (m : Map) (down : Bool) (t3 : T) : T :=
  match feetV down t3 (tileAt m t3 3 0x20) (tileAt m t3 0x0C 0x20) with
  | none => impede t3 t3.s.move
  | some t4 => if t4.evt == 4 then t4 else sides t4 (tileAt m t4 2 0x18) (tileAt m t4 0x0D 0x18)

theorem collide_split (m : Map) (down : Bool) (t0 : T) :
    collide m down t0 =
      (let t1 : T := if t0.s.st == 0 || t0.s.st == 3 then { t0 with s := { t0.s with st := 2 } } else t0
       if t1.yh != 1 then t1 else
       let t2 : T := { t1 with coll := 0xFF }
       if t2.s.y ≥ 0xCF then t2 else body m down (headCheck m t2)) := by
  delta collide; exact rfl

theorem body_eq {m' m : Map} (h : CoinSub m' m) (hn : CoinNext m) (down : Bool) (t3 : T) :
    body m' down t3 = body m down t3 := by
  unfold body
  rw [feetV_eq down _ _ _ _ _ (tileAt_rel h _ 3 0x20) (tileAt_rel h _ 0x0C 0x20)
    (tileAt_next hn _ 3 0x0C 0x20 (by decide) (by decide))]
  cases feetV down t3 (tileAt m t3 3 0x20) (tileAt m t3 0x0C 0x20) with
  | none => rfl
  | some t4 =>
    simp only
    rw [sides_eq _ _ _ _ _ (tileAt_rel h t4 2 0x18) (tileAt_rel h t4 0x0D 0x18)
      (tileAt_next hn t4 2 0x0D 0x18 (by decide) (by decide))]

theorem collide_coinSub {m' m : Map} (h : CoinSub m' m) (hn : CoinNext m) (down : Bool) (t0 : T) :
    collide m' down t0 = collide m down t0 := by
  rw [collide_split, collide_split]
  simp only [headCheck_eq h, body_eq h hn]

/-- **The step on a map with coins taken is the step on the map.** -/
theorem tStep_coinSub {m' m : Map} (h : CoinSub m' m) (hn : CoinNext m) (x : In) (t : T) :
    tStep m' x t = tStep m x t := by
  unfold tStep
  simp only
  exact collide_coinSub h hn _ _

/-! ## The room -/

theorem byteArray_oob (a : ByteArray) (i : Nat) (h : a.size ≤ i) : a.get! i = 0 := by
  cases a with
  | mk bs =>
    show bs[i]! = 0
    have h' : bs.size ≤ i := h
    rw [getElem!_neg bs i (by omega)]
    rfl

theorem bonusMap_size : bonusMap.data.size = 416 := by native_decide

theorem bonusMap_oob (col row : Nat) (hc : 32 ≤ col) (hr : row < 13) : bonusMap.tile col row = 0 := by
  unfold Map.tile
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [bonusMap]))]
  apply byteArray_oob
  rw [bonusMap_size]; simp [bonusMap]; omega

theorem coinNext_check : (List.range 32).all (fun c => (List.range 13).all fun r =>
    !coinT (bonusMap.tile c r) || (bonusMap.tile (c + 1) r == 0 || coinT (bonusMap.tile (c + 1) r))) = true := by
  native_decide

/-- In the room, right of a coin there is nothing or a coin. -/
theorem coinNext_bonus : CoinNext bonusMap := by
  intro col row hr hc
  rcases Nat.lt_or_ge col 32 with hcol | hcol
  · have := List.all_eq_true.mp (List.all_eq_true.mp coinNext_check col (List.mem_range.mpr hcol)) row
      (List.mem_range.mpr hr)
    simp only [hc, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  · rw [bonusMap_oob col row hcol hr] at hc
    exact absurd hc (by decide)

/-- **The step on the room's buffer with coins taken is the step on `bonusMap`.** -/
theorem tStep_bonus {m' : Map} (h : CoinSub m' bonusMap) (x : In) (t : T) : tStep m' x t = tStep bonusMap x t :=
  tStep_coinSub h coinNext_bonus x t

end Smb.Routine.BonusMapKeep

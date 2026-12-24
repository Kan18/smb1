import Smb.Routine.BonusMapKeep

/-!
# The ceiling's bounce tile doesn't change the terrain model

When small Mario's head hits a ceiling brick (`$52`, row 0), `PlayerHeadCollision` puts the bounce tile `$23` in its
place for the bounce, and `BlockObjMT_Updater` puts the brick back. The bounce timer `$0784` (`T.t784`) starts with the
bump.

`collide` on the buffer with bounce tiles gives the same result as on the buffer without them:

* a foot or side probe reads a tile only through tests that `$23` and `$52` both pass or both fail (`fs_23`);
* the head check finds `$23` solid and stops the jump (`vy := 1`). On `$52`, which isn't solid, the model stops it the
  same way while the bounce timer runs. So the head is asked of the state: if its tile is a bounce tile, the timer
  runs (`HeadOk`).

`collide_bounce`: for `m'` that is `m` with some `$52`s turned to `$23` (`Bounce m' m`), `collide m' = collide m` under
`HeadOk`. `tStep_bufSub` adds the coins (`BonusMapKeep`) for the room.
-/

namespace Smb.Routine.BonusBufSub
open Smb.Movement Smb.Goal.BonusRoom
open Smb.Routine.BonusMapKeep (CoinSub coinNext_bonus tStep_bonus collide_split body feetV feetC cOf sides act sideV
  feetV_C)

/-- A tile and its bounce state. -/
def Bnc (a' a : UInt8) : Prop := a' = a ∨ (a = 0x52 ∧ a' = 0x23)

/-- `m'` is `m` with some bricks bouncing. -/
def Bounce (m' m : Map) : Prop := ∀ col row, row < 13 → Bnc (m'.tile col row) (m.tile col row)

theorem tileAt_bnc {m' m : Map} (h : Bounce m' m) (t : T) (x y : Nat) : Bnc (tileAt m' t x y) (tileAt m t x y) := by
  unfold tileAt
  simp only
  split
  · exact Or.inl rfl
  · apply h; omega

/-! ## Feet and sides -/

theorem climb23 : climbT 0x23 = false := by decide
theorem climb52 : climbT 0x52 = false := by decide
theorem coin23 : coinT 0x23 = false := by decide
theorem coin52 : coinT 0x52 = false := by decide
theorem solid23 : solidT 0x23 = true := by decide
theorem solid52 : solidT 0x52 = false := by decide

theorem cOf_left {l : UInt8} (r : UInt8) (hc : coinT l = false) (h0 : l ≠ 0) : cOf l r = l := by
  have hb : (l == 0) = false := by simp [h0]
  have hn : (l != 0) = true := by simp [h0]
  simp [cOf, hc, hb, hn]

theorem cOf_bnc (l' l r' r : UInt8) (hl : Bnc l' l) (hr : Bnc r' r) : Bnc (cOf l' r') (cOf l r) := by
  rcases hl with rfl | ⟨rfl, rfl⟩
  · rcases hr with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · by_cases h1 : coinT l' = true
      · left; simp [cOf, h1]
      · by_cases h0 : l' = 0
        · subst h0; right; decide
        · left
          have h1' : coinT l' = false := by simpa using h1
          simp [cOf, h1', h0]
  · rcases hr with rfl | ⟨rfl, rfl⟩
    · right; exact ⟨cOf_left _ coin52 (by decide), cOf_left _ coin23 (by decide)⟩
    · right; exact ⟨cOf_left _ coin52 (by decide), cOf_left _ coin23 (by decide)⟩

theorem feetC_bnc (t : T) (c' c : UInt8) (b : Bool) (h : Bnc c' c) : feetC t c' b = feetC t c b := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · simp [feetC, climb23, climb52]

theorem feetV_bnc (d : Bool) (t : T) (l' l r' r : UInt8) (hl : Bnc l' l) (hr : Bnc r' r) :
    feetV d t l' r' = feetV d t l r := by
  rw [feetV_C, feetV_C, feetC_bnc t _ _ _ (cOf_bnc l' l r' r hl hr)]
  have e1 : (r' == 0x11) = (r == 0x11) := by rcases hr with rfl | ⟨rfl, rfl⟩ <;> rfl
  have e2 : (l' == 0x10) = (l == 0x10) := by rcases hl with rfl | ⟨rfl, rfl⟩ <;> rfl
  rw [e1, e2]

theorem sideHit_23 (t : T) (d : UInt8) : sideHit t 0x23 d = sideHit t 0x52 d := by
  simp [sideHit, climb23, climb52, coin23, coin52]

theorem act_bnc (t : T) (c' c d : UInt8) (K : T) (h : Bnc c' c) : act t c' d K = act t c d K := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · unfold act sideV
    by_cases h1 : t.s.y < 0x20 <;> by_cases h2 : t.s.y < 8 <;> by_cases h3 : t.s.y ≥ 0xD0 <;>
      by_cases h4 : t.s.y ≥ 0xE4 <;> simp [h1, h2, h3, h4, sideHit_23]

theorem sides_bnc (t : T) (L' L R' R : UInt8) (hL : Bnc L' L) (hR : Bnc R' R) : sides t L' R' = sides t L R := by
  unfold sides
  rw [act_bnc t _ _ _ _ hL, act_bnc t _ _ _ _ hR]

theorem body_bnc {m' m : Map} (h : Bounce m' m) (d : Bool) (t3 : T) : body m' d t3 = body m d t3 := by
  unfold body
  rw [feetV_bnc d _ _ _ _ _ (tileAt_bnc h _ 3 0x20) (tileAt_bnc h _ 0x0C 0x20)]
  cases feetV d t3 (tileAt m t3 3 0x20) (tileAt m t3 0x0C 0x20) with
  | none => rfl
  | some t4 =>
    simp only
    rw [sides_bnc _ _ _ _ _ (tileAt_bnc h t4 2 0x18) (tileAt_bnc h t4 0x0D 0x18)]

/-! ## The head -/

/-- If the head's tile is a bounce tile where the map has a brick, the bounce timer runs. -/
def HeadOk (m' m : Map) (t : T) : Prop := tileAt m' t 8 0x12 ≠ tileAt m t 8 0x12 → t.t784 ≠ 0

theorem headCheck_bnc {m' m : Map} (h : Bounce m' m) (t : T) (hh : HeadOk m' m t) :
    headCheck m' t = headCheck m t := by
  unfold headCheck
  rcases tileAt_bnc h t 8 0x12 with e | ⟨e1, e2⟩
  · rw [e]
  · have ht := hh (by rw [e1, e2]; decide)
    rw [e1, e2]
    simp [ht, solid23, solid52, coin23, coin52]

theorem headOk_congr {m' m : Map} {t t' : T} (hh : HeadOk m' m t) (hp : t'.pos = t.pos) (hy : t'.s.y = t.s.y)
    (ht : t'.t784 = t.t784) : HeadOk m' m t' := by
  unfold HeadOk tileAt T.pixel at *
  rw [hp, hy, ht]; exact hh

theorem rest_bounce {m' m : Map} (h : Bounce m' m) (d : Bool) (t1 : T) (hh : HeadOk m' m t1) :
    (if t1.yh != 1 then t1 else
      let t2 : T := { t1 with coll := 0xFF }
      if t2.s.y ≥ 0xCF then t2 else body m' d (headCheck m' t2)) =
    (if t1.yh != 1 then t1 else
      let t2 : T := { t1 with coll := 0xFF }
      if t2.s.y ≥ 0xCF then t2 else body m d (headCheck m t2)) := by
  simp only
  split
  · rfl
  · split
    · rfl
    · rw [body_bnc h, headCheck_bnc h ({ t1 with coll := 0xFF } : T) (headOk_congr hh rfl rfl rfl)]

/-- **`collide` doesn't see bounce tiles**, given the head's fact. -/
theorem collide_bounce {m' m : Map} (h : Bounce m' m) (d : Bool) (t0 : T) (hh : HeadOk m' m t0) :
    collide m' d t0 = collide m d t0 := by
  rw [collide_split, collide_split]
  exact rest_bounce h d _ (by split <;> exact headOk_congr hh rfl rfl rfl)

/-! ## The room -/

/-- `tStep` before the collision. -/
def preT (i : In) (t0 : T) : T :=
  let rawlr : UInt8 := (if i.r then 1 else 0) ||| (if i.l then 2 else 0)
  let a : UInt8 := if i.a then 0x80 else 0
  let s0 := t0.s
  let lr : UInt8 := if i.down && s0.st == 0 then 0 else rawlr
  let s1 := Smb.Movement.jumpStart a { s0 with t783 := if s0.t783 != 0 then s0.t783 - 1 else 0 }
  let t784 : UInt8 := if t0.t784 != 0 then t0.t784 - 1 else 0
  let maxr := Smb.Movement.tbl3 0x28 0x18 0x10 (Smb.Movement.speedClass lr i.b s1)
  let maxl := Smb.Movement.tbl3 0xD8 0xE8 0xF0 (Smb.Movement.speedClass lr i.b s1)
  let flo : UInt16 := (Smb.Movement.tbl3 0xE4 0x98 0xD0 (Smb.Movement.frictionClass lr i.b s1)).toUInt16
  let add : UInt16 := if s1.face != s1.move then flo <<< 1 else flo
  let s2 := Smb.Movement.routine rawlr lr a i (Smb.Movement.timerSet lr i.b s1)
  let s3 := Smb.Movement.setMove (Smb.Movement.tFriction lr (lr &&& t0.coll) maxr maxl add s2)
  let p : UInt32 := (t0.pos + ((if s3.v < 0x80 then s3.v.toUInt32 else s3.v.toUInt32 ||| 0xFFFFFF00) * 16)) &&& 0xFFFFFF
  let t1 := Smb.Movement.tFall { t0 with s := s3, pos := p, t784 := t784 }
  { t1 with s := { t1.s with prevA := a } }

theorem tStep_pre (m : Map) (i : In) (t : T) : tStep m i t = collide m i.down (preT i t) := rfl

/-- **The room's step on its buffer**: with some coins taken and some ceiling bricks bouncing, and the bounce timer
running when the head is at a bouncing brick, the step is the step on `bonusMap`. -/
theorem tStep_room {m' m'' : Map} (hb : Bounce m' m'') (hc : CoinSub m'' bonusMap) (x : In) (t : T)
    (hh : HeadOk m' m'' (preT x t)) : tStep m' x t = tStep bonusMap x t := by
  rw [tStep_pre, collide_bounce hb _ _ hh, ← tStep_pre, tStep_bonus hc]

end Smb.Routine.BonusBufSub

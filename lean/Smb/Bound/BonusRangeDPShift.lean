import Smb.Movement.Terrain
import Std.Tactic.BVDecide

namespace Smb.Goal.BonusDP
open Smb.Movement

/-- A state with the position's low byte and the speed's fraction replaced. -/
def setLow (k : T) (p q : UInt8) : T :=
  { k with pos := (k.pos &&& 0xFFFFFF00) ||| p.toUInt32, s := { k.s with f := q } }

theorem pixel_setLow (t : T) (p q : UInt8) : (setLow t p q).pixel = t.pixel := by
  simp only [T.pixel, setLow]
  congr 1
  bv_decide

theorem tileAt_setLow (m : Map) (t : T) (p q : UInt8) (x y : Nat) : tileAt m (setLow t p q) x y = tileAt m t x y := by
  simp only [tileAt, pixel_setLow]; rfl

theorem tFall_setLow (t : T) (p q : UInt8) : tFall (setLow t p q) = setLow (tFall t) p q := by
  unfold tFall setLow
  dsimp only
  split <;> rfl

theorem impede_setLow (t : T) (p q : UInt8) (d : UInt8) : impede (setLow t p q) d = setLow (impede t d) p q := by
  unfold impede setLow
  dsimp only
  have h1 : ∀ x : UInt32, ((x &&& 0xFFFFFF00 ||| p.toUInt32) - 0x100) &&& 0xFFFFFF = (((x - 0x100) &&& 0xFFFFFF) &&& 0xFFFFFF00) ||| p.toUInt32 := by
    intro x; bv_decide
  have h2 : ∀ x : UInt32, ((x &&& 0xFFFFFF00 ||| p.toUInt32) + 0x100) &&& 0xFFFFFF = (((x + 0x100) &&& 0xFFFFFF) &&& 0xFFFFFF00) ||| p.toUInt32 := by
    intro x; bv_decide
  split <;> split <;> simp only [h1, h2]

end Smb.Goal.BonusDP

namespace Smb.Goal.BonusDP
open Smb.Movement

theorem headCheck_setLow (m : Map) (t : T) (p q : UInt8) : headCheck m (setLow t p q) = setLow (headCheck m t) p q := by
  unfold headCheck
  simp only [tileAt_setLow]
  unfold setLow
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> rfl

theorem sideTile_setLow (m : Map) (t : T) (p q : UInt8) (x : Nat) : sideTile m (setLow t p q) x = sideTile m t x := by
  unfold sideTile
  simp only [tileAt_setLow]
  rfl

@[simp] theorem setLow_st (t : T) (p q : UInt8) : (setLow t p q).s.st = t.s.st := rfl
@[simp] theorem setLow_face (t : T) (p q : UInt8) : (setLow t p q).s.face = t.s.face := rfl
@[simp] theorem setLow_move (t : T) (p q : UInt8) : (setLow t p q).s.move = t.s.move := rfl
@[simp] theorem setLow_v (t : T) (p q : UInt8) : (setLow t p q).s.v = t.s.v := rfl
@[simp] theorem setLow_y (t : T) (p q : UInt8) : (setLow t p q).s.y = t.s.y := rfl
@[simp] theorem setLow_vy (t : T) (p q : UInt8) : (setLow t p q).s.vy = t.s.vy := rfl
@[simp] theorem setLow_yh (t : T) (p q : UInt8) : (setLow t p q).yh = t.yh := rfl
@[simp] theorem setLow_evt (t : T) (p q : UInt8) : (setLow t p q).evt = t.evt := rfl
@[simp] theorem setLow_t784 (t : T) (p q : UInt8) : (setLow t p q).t784 = t.t784 := rfl

theorem upd_evt (t : T) (p q e : UInt8) :
    ({ s := (setLow t p q).s, pos := (setLow t p q).pos, yh := (setLow t p q).yh, coll := (setLow t p q).coll,
       t784 := (setLow t p q).t784, evt := e } : T) =
      setLow { s := t.s, pos := t.pos, yh := t.yh, coll := t.coll, t784 := t.t784, evt := e } p q := rfl

theorem ite_setLow (c : Prop) [Decidable c] (a b : T) (p q : UInt8) :
    (if c then setLow a p q else setLow b p q) = setLow (if c then a else b) p q := by
  split <;> rfl

theorem nib_setLow (t : T) (p q : UInt8) : ((setLow t p q).pos >>> 8) &&& (15 : UInt32) = (t.pos >>> 8) &&& 15 := by
  simp only [setLow]; bv_decide

theorem sideHit_setLow (t : T) (p q c d : UInt8) : sideHit (setLow t p q) c d = setLow (sideHit t c d) p q := by
  unfold sideHit
  simp only [nib_setLow, setLow_st, setLow_face]
  by_cases h1 : (c == 0xFF || c == 0x5F || c == 0x60) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : climbT c = true
    · simp only [h2, ↓reduceIte]
      rw [upd_evt, ite_setLow]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : coinT c = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        rw [upd_evt]
        by_cases h4 : (t.s.st == 0 && t.s.face == 1 && (c == 108 || c == 31)) = true <;>
          simp only [h4, ↓reduceIte, impede_setLow, Bool.false_eq_true]

/-! ## `collide`, in pieces -/

def c1 (t0 : T) : T := if t0.s.st == 0 || t0.s.st == 3 then { t0 with s := { t0.s with st := 2 } } else t0

def cSides (m : Map) (t4 : T) : T :=
  match sideTile m t4 2 with
  | some c => sideHit t4 c 2
  | none =>
    match sideTile m t4 0x0D with
    | some c => sideHit t4 c 1
    | none => t4

def cFeet (m : Map) (down : Bool) (t3 : T) : Option T :=
  let l := tileAt m t3 3 0x20
  let r := tileAt m t3 0x0C 0x20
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

def cAfter (m : Map) (down : Bool) (t3 : T) : T :=
  match cFeet m down t3 with
  | none => impede t3 t3.s.move
  | some t4 => if t4.evt == 4 then t4 else cSides m t4

def cColl (t1 : T) : T := { t1 with coll := 0xFF }

theorem collide_eq (m : Map) (down : Bool) (t0 : T) : collide m down t0 =
    (if (c1 t0).yh != 1 then c1 t0 else if (cColl (c1 t0)).s.y ≥ 0xCF then cColl (c1 t0) else cAfter m down (headCheck m (cColl (c1 t0)))) := by
  rfl

theorem c1_setLow (t : T) (p q : UInt8) : c1 (setLow t p q) = setLow (c1 t) p q := by
  unfold c1
  by_cases h : (t.s.st == 0 || t.s.st == 3) = true <;> simp only [setLow_st, h, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem cColl_setLow (t : T) (p q : UInt8) : cColl (setLow t p q) = setLow (cColl t) p q := rfl

theorem cSides_setLow (m : Map) (t : T) (p q : UInt8) : cSides m (setLow t p q) = setLow (cSides m t) p q := by
  unfold cSides
  rw [sideTile_setLow, sideTile_setLow]
  cases sideTile m t 2 with
  | some c => exact sideHit_setLow t p q c 2
  | none =>
    cases sideTile m t 0x0D with
    | some c => exact sideHit_setLow t p q c 1
    | none => rfl

theorem cFeet_setLow (m : Map) (d : Bool) (t : T) (p q : UInt8) : cFeet m d (setLow t p q) = (cFeet m d t).map (setLow · p q) := by
  unfold cFeet
  simp only [tileAt_setLow, setLow_vy, setLow_y, setLow_evt, apply_ite (Option.map (setLow · p q)), Option.map_some,
    Option.map_none]
  rfl

theorem cAfter_setLow (m : Map) (d : Bool) (t : T) (p q : UInt8) : cAfter m d (setLow t p q) = setLow (cAfter m d t) p q := by
  unfold cAfter
  rw [cFeet_setLow]
  cases cFeet m d t with
  | none => simp only [Option.map_none, setLow_move]; exact impede_setLow t p q _
  | some t4 =>
    simp only [Option.map_some, setLow_evt]
    by_cases h : (t4.evt == 4) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, cSides_setLow]

theorem collide_setLow (m : Map) (d : Bool) (t : T) (p q : UInt8) : collide m d (setLow t p q) = setLow (collide m d t) p q := by
  rw [collide_eq, collide_eq, c1_setLow, cColl_setLow, headCheck_setLow, cAfter_setLow]
  simp only [setLow_yh, setLow_y]
  by_cases h1 : ((c1 t).yh != 1) = true <;> simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (cColl (c1 t)).s.y ≥ 0xCF <;> simp only [h2, ↓reduceIte]

/-! ## Up to friction -/

def fset (s : S) (q : UInt8) : S := { s with f := q }

theorem jumpStart_f (a : UInt8) (s : S) (q : UInt8) : jumpStart a (fset s q) = fset (jumpStart a s) q := by
  unfold jumpStart fset
  by_cases h : (a != 0 && s.prevA == 0 && s.st == 0) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem timerSet_f (lr : UInt8) (b : Bool) (s : S) (q : UInt8) : timerSet lr b (fset s q) = fset (timerSet lr b s) q := by
  unfold timerSet fset
  by_cases h : (s.st == 0 && lr == s.move && b) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

/-- The skid check clears the speed's fraction. -/
def skidZ (mask : UInt8) (s : S) : Bool := !(0x1C ≤ s.abs) && !(mask != 0 && (mask &&& 3) == s.move) && (mask != 0 && s.abs < 0x0B)

theorem skid_f (mask lr : UInt8) (s : S) (q : UInt8) : skid mask lr (fset s q) = fset (skid mask lr s) (if skidZ mask s then 0 else q) := by
  unfold skid fset skidZ
  by_cases h1 : 0x1C ≤ s.abs
  · simp only [h1, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and]
    by_cases h4 : (lr != 0) = true <;> simp only [h4, ↓reduceIte, Bool.false_eq_true]
  · simp only [h1, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
    by_cases h2 : (mask != 0 && (mask &&& 3) == s.move) = true
    · simp only [h2, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      by_cases h4 : (lr != 0) = true <;> simp only [h4, ↓reduceIte, Bool.false_eq_true]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases h3 : (mask != 0 && decide (s.abs < 0x0B)) = true
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (lr != 0) = true <;> simp only [h4, ↓reduceIte, Bool.false_eq_true]
      · simp only [h3, ↓reduceIte, Bool.false_eq_true]
        by_cases h4 : (lr != 0) = true <;> simp only [h4, ↓reduceIte, Bool.false_eq_true]

def mask (rawlr : UInt8) (i : In) : UInt8 := rawlr ||| (if i.b then 0x40 else 0) ||| (if i.other || i.down then 0x20 else 0)

theorem routine_f (rawlr lr a : UInt8) (i : In) (s : S) (q : UInt8) :
    routine rawlr lr a i (fset s q) = fset (routine rawlr lr a i s) (if s.st == 0 && skidZ (mask rawlr i) s then 0 else q) := by
  unfold routine
  have e1 : (fset s q).st = s.st := rfl
  have e2 : (fset s q).vy = s.vy := rfl
  have e3 : (fset s q).prevA = s.prevA := rfl
  have e4 : (fset s q).y0 = s.y0 := rfl
  have e5 : (fset s q).y = s.y := rfl
  have e6 : (fset s q).rise = s.rise := rfl
  simp only [e1, e2, e3, e4, e5, e6]
  by_cases h0 : (s.st == 0) = true
  · simp only [h0, ↓reduceIte, Bool.true_and]
    exact skid_f _ lr s q
  · simp only [h0, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
    by_cases h1 : (s.st == 1) = true
    · simp only [h1, ↓reduceIte]
      split <;> rfl
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]; rfl

theorem setMove_f (s : S) (q : UInt8) : setMove (fset s q) = fset (setMove s) q := by
  unfold setMove fset
  by_cases h : (s.v != 0) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem carryR (q q0 q1 lo : UInt8) (h1 : q0 ≤ q) (h2 : q ≤ q1) (hw : (q0 + lo).toNat + (q1 - q0).toNat ≤ 255) :
    (q.toUInt16 + lo.toUInt16 > 255) = (q0.toUInt16 + lo.toUInt16 > 255) := by
  have : (q0 + lo).toUInt16 + (q1 - q0).toUInt16 ≤ 255 := by
    rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]; simp only [UInt8.toNat_toUInt16, show (255 : UInt16).toNat = 255 from rfl]; omega
  apply propext; bv_decide

theorem carryL (q q0 q1 lo : UInt8) (h1 : q0 ≤ q) (h2 : q ≤ q1) (hw : (q0 - lo).toNat + (q1 - q0).toNat ≤ 255) :
    (q < lo) = (q0 < lo) := by
  have : (q0 - lo).toUInt16 + (q1 - q0).toUInt16 ≤ 255 := by
    rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]; simp only [UInt8.toNat_toUInt16, show (255 : UInt16).toNat = 255 from rfl]; omega
  apply propext; bv_decide

theorem tFriction_f (lr jl maxr maxl : UInt8) (add : UInt16) (s : S) (q q0 q1 : UInt8) (h1 : q0 ≤ q) (h2 : q ≤ q1)
    (hw : (tFriction lr jl maxr maxl add (fset s q0)).f.toNat + (q1 - q0).toNat ≤ 255) :
    tFriction lr jl maxr maxl add (fset s q) =
      fset (tFriction lr jl maxr maxl add (fset s q0)) ((tFriction lr jl maxr maxl add (fset s q0)).f + (q - q0)) := by
  unfold tFriction at hw ⊢
  have e1 : ∀ q, (fset s q).st = s.st := fun _ => rfl
  have e2 : ∀ q, (fset s q).v = s.v := fun _ => rfl
  have e3 : ∀ q, (fset s q).f = q := fun _ => rfl
  simp only [e1, e2, e3] at hw ⊢
  by_cases c1 : (s.st == 0 || lr != 0) = true
  · simp only [c1, ↓reduceIte] at hw ⊢
    by_cases c2 : (jl != 0 && jl &&& 1 != 0 || jl == 0 && s.v != 0 && decide (0x80 ≤ s.v)) = true
    · simp only [c2, ↓reduceIte] at hw ⊢
      have hc := carryR q q0 q1 add.toUInt8 h1 h2 hw
      unfold rightV
      simp only [hc]
      have hf : q + add.toUInt8 = q0 + add.toUInt8 + (q - q0) := by bv_decide
      simp only [hf]; rfl
    · simp only [c2, ↓reduceIte, Bool.false_eq_true] at hw ⊢
      by_cases c3 : (jl != 0 || s.v != 0) = true
      · simp only [c3, ↓reduceIte] at hw ⊢
        have hc := carryL q q0 q1 add.toUInt8 h1 h2 hw
        unfold leftV
        simp only [hc]
        have hf : q - add.toUInt8 = q0 - add.toUInt8 + (q - q0) := by bv_decide
        simp only [hf]; rfl
      · simp only [c3, ↓reduceIte, Bool.false_eq_true]
        unfold fset
        congr 2
        bv_decide
  · simp only [c1, ↓reduceIte, Bool.false_eq_true]
    unfold fset
    congr 2
    bv_decide

/-! ## `tStep`, in pieces -/

/-- `tStep` up to friction: `lr`, the friction's limits and step, and the state after the skid check. -/
structure Pre where
  lr : UInt8
  maxr : UInt8
  maxl : UInt8
  add : UInt16
  s2 : S

def rawlrOf (i : In) : UInt8 := (if i.r then 1 else 0) ||| (if i.l then 2 else 0)
def aOf (i : In) : UInt8 := if i.a then 0x80 else 0
def lrOf (i : In) (s0 : S) : UInt8 := if i.down && s0.st == 0 then 0 else rawlrOf i
def s1Of (i : In) (s0 : S) : S := jumpStart (aOf i) { s0 with t783 := if s0.t783 != 0 then s0.t783 - 1 else 0 }

def pre (i : In) (t0 : T) : Pre :=
  let lr := lrOf i t0.s
  let s1 := s1Of i t0.s
  let flo : UInt16 := (tbl3 0xE4 0x98 0xD0 (frictionClass lr i.b s1)).toUInt16
  ⟨lr, tbl3 0x28 0x18 0x10 (speedClass lr i.b s1), tbl3 0xD8 0xE8 0xF0 (speedClass lr i.b s1),
    if s1.face != s1.move then flo <<< 1 else flo, routine (rawlrOf i) lr (aOf i) i (timerSet lr i.b s1)⟩

def s3Of (pr : Pre) (coll : UInt8) : S := setMove (tFriction pr.lr (pr.lr &&& coll) pr.maxr pr.maxl pr.add pr.s2)

def movePos (pos : UInt32) (v : UInt8) : UInt32 := (pos + ((if v < 0x80 then v.toUInt32 else v.toUInt32 ||| 0xFFFFFF00) * 16)) &&& 0xFFFFFF

def midOf (i : In) (t0 : T) : T :=
  let s3 := s3Of (pre i t0) t0.coll
  { t0 with s := s3, pos := movePos t0.pos s3.v, t784 := if t0.t784 != 0 then t0.t784 - 1 else 0 }

def setPrevA (i : In) (t : T) : T := { t with s := { t.s with prevA := if i.a then 0x80 else 0 } }

def tail (m : Map) (i : In) (t1 : T) : T := collide m i.down (setPrevA i (tFall t1))

theorem midOf_eq (i : In) (t0 : T) : midOf i t0 =
    (let rawlr : UInt8 := (if i.r then 1 else 0) ||| (if i.l then 2 else 0)
    let a : UInt8 := if i.a then 0x80 else 0
    let s0 := t0.s
    let lr : UInt8 := if i.down && s0.st == 0 then 0 else rawlr
    let s1 := jumpStart a { s0 with t783 := if s0.t783 != 0 then s0.t783 - 1 else 0 }
    let t784 : UInt8 := if t0.t784 != 0 then t0.t784 - 1 else 0
    let maxr := tbl3 0x28 0x18 0x10 (speedClass lr i.b s1)
    let maxl := tbl3 0xD8 0xE8 0xF0 (speedClass lr i.b s1)
    let flo : UInt16 := (tbl3 0xE4 0x98 0xD0 (frictionClass lr i.b s1)).toUInt16
    let add : UInt16 := if s1.face != s1.move then flo <<< 1 else flo
    let s2 := routine rawlr lr a i (timerSet lr i.b s1)
    let s3 := setMove (tFriction lr (lr &&& t0.coll) maxr maxl add s2)
    let p : UInt32 := (t0.pos + ((if s3.v < 0x80 then s3.v.toUInt32 else s3.v.toUInt32 ||| 0xFFFFFF00) * 16)) &&& 0xFFFFFF
    { t0 with s := s3, pos := p, t784 := t784 }) := rfl

theorem tStep_eq (m : Map) (i : In) (t0 : T) : tStep m i t0 = tail m i (midOf i t0) := by
  rw [midOf_eq]
  unfold tStep tail setPrevA
  dsimp only

theorem tail_setLow (m : Map) (i : In) (t : T) (p q : UInt8) : tail m i (setLow t p q) = setLow (tail m i t) p q := by
  unfold tail
  rw [tFall_setLow, show setPrevA i (setLow (tFall t) p q) = setLow (setPrevA i (tFall t)) p q from rfl]
  exact collide_setLow m i.down _ p q

theorem setLow_self (t : T) : setLow t t.pos.toUInt8 t.s.f = t := by
  unfold setLow
  have : (t.pos &&& 0xFFFFFF00) ||| t.pos.toUInt8.toUInt32 = t.pos := by bv_decide
  rw [this]

theorem setLow_setLow (t : T) (a b p q : UInt8) : setLow (setLow t a b) p q = setLow t p q := by
  unfold setLow
  have : ((t.pos &&& 0xFFFFFF00 ||| a.toUInt32) &&& 0xFFFFFF00) ||| p.toUInt32 = (t.pos &&& 0xFFFFFF00) ||| p.toUInt32 := by bv_decide
  simp only [this]

theorem lowP_setLow (t : T) (p q : UInt8) : (setLow t p q).pos.toUInt8 = p := by
  unfold setLow; dsimp only; bv_decide

theorem lowF_setLow (t : T) (p q : UInt8) : (setLow t p q).s.f = q := rfl

/-- The position's low byte under a move: one carry over the piece. -/
theorem movePos_low (h : UInt32) (v p p0 p1 : UInt8) (h1 : p0 ≤ p) (h2 : p ≤ p1)
    (hw : (movePos ((h &&& 0xFFFFFF00) ||| p0.toUInt32) v).toUInt8.toNat + (p1 - p0).toNat ≤ 255) :
    movePos ((h &&& 0xFFFFFF00) ||| p.toUInt32) v =
      (movePos ((h &&& 0xFFFFFF00) ||| p0.toUInt32) v &&& 0xFFFFFF00) |||
        ((movePos ((h &&& 0xFFFFFF00) ||| p0.toUInt32) v).toUInt8 + (p - p0)).toUInt32 := by
  unfold movePos at hw ⊢
  have hw' : (((h &&& 0xFFFFFF00 ||| p0.toUInt32) + (if v < 0x80 then v.toUInt32 else v.toUInt32 ||| 0xFFFFFF00) * 16) &&& 0xFFFFFF).toUInt8.toUInt16 + (p1 - p0).toUInt16 ≤ 255 := by
    rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]; simp only [UInt8.toNat_toUInt16, show (255 : UInt16).toNat = 255 from rfl]; omega
  split at hw' <;> split <;> bv_decide

/-! ## The friction's input, with the fraction replaced -/

/-- Whether the skid check clears the speed's fraction on this input. -/
def Zc (i : In) (s0 : S) : Bool :=
  let s1 := timerSet (lrOf i s0) i.b (s1Of i s0)
  s1.st == 0 && skidZ (mask (rawlrOf i) i) s1

theorem s1Of_fset (i : In) (s : S) (q : UInt8) : s1Of i (fset s q) = fset (s1Of i s) q := by
  unfold s1Of
  rw [show ({ fset s q with t783 := if (fset s q).t783 != 0 then (fset s q).t783 - 1 else 0 } : S) =
    fset { s with t783 := if s.t783 != 0 then s.t783 - 1 else 0 } q from rfl, jumpStart_f]

theorem fset_fset (s : S) (a b : UInt8) : fset (fset s a) b = fset s b := rfl

theorem pre_fset (i : In) (k : T) (q : UInt8) :
    pre i { k with s := fset k.s q } =
      { pre i k with s2 := fset (pre i k).s2 (if Zc i k.s then 0 else q) } := by
  have h1 : ∀ (lr : UInt8) (b : Bool) (X : S), speedClass lr b (fset X q) = speedClass lr b X := fun _ _ _ => rfl
  have h2 : ∀ (lr : UInt8) (b : Bool) (X : S), frictionClass lr b (fset X q) = frictionClass lr b X := fun _ _ _ => rfl
  have h3 : ∀ X : S, (fset X q).face = X.face := fun _ => rfl
  have h4 : ∀ X : S, (fset X q).move = X.move := fun _ => rfl
  have h5 : ∀ X : S, (fset X q).st = X.st := fun _ => rfl
  have h6 : lrOf i (fset k.s q) = lrOf i k.s := rfl
  have h7 : ∀ (lr : UInt8) (b : Bool) (X : S), timerSet lr b (fset X q) = fset (timerSet lr b X) q := fun _ _ _ => timerSet_f _ _ _ _
  unfold pre
  dsimp only
  rw [h6, s1Of_fset, h1, h2, h3, h4, h7, routine_f]
  unfold Zc
  rfl

theorem pre_setLow (i : In) (k : T) (p q : UInt8) :
    pre i (setLow k p q) = { pre i k with s2 := fset (pre i k).s2 (if Zc i k.s then 0 else q) } :=
  pre_fset i k q

theorem setMove_fval (s : S) : (setMove s).f = s.f := by
  unfold setMove; split <;> rfl

theorem setMove_vval (s : S) (q : UInt8) : (setMove (fset s q)).v = (setMove s).v := by
  rw [setMove_f]; rfl

theorem fset_self (s : S) : fset s s.f = s := rfl

/-- The state after friction, with the fraction replaced. -/
theorem s3_shift (i : In) (k : T) (p p0 q q0 q1 qr : UInt8)
    (hq : Zc i k.s = false → q0 ≤ q ∧ q ≤ q1 ∧ qr = q0)
    (hwf : Zc i k.s = false → (s3Of (pre i (setLow k p0 qr)) k.coll).f.toNat + (q1 - q0).toNat ≤ 255) :
    s3Of (pre i (setLow k p q)) k.coll =
      fset (s3Of (pre i (setLow k p0 qr)) k.coll)
        (if Zc i k.s then (s3Of (pre i (setLow k p0 qr)) k.coll).f else (s3Of (pre i (setLow k p0 qr)) k.coll).f + (q - q0)) := by
  rw [pre_setLow, pre_setLow] at *
  unfold s3Of at *
  dsimp only at *
  cases hz : Zc i k.s
  · obtain ⟨h1, h2, hqr⟩ := hq hz
    subst hqr
    have hw := hwf hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte, setMove_fval] at hw ⊢
    rw [tFriction_f _ _ _ _ _ _ q qr q1 h1 h2 hw, setMove_f]
  · simp only [↓reduceIte]
    exact (fset_self _).symm

theorem midOf_s (i : In) (t0 : T) : (midOf i t0).s = s3Of (pre i t0) t0.coll := by simp only [midOf]
theorem midOf_pos (i : In) (t0 : T) : (midOf i t0).pos = movePos t0.pos (s3Of (pre i t0) t0.coll).v := by simp only [midOf]
theorem fset_v (s : S) (q : UInt8) : (fset s q).v = s.v := rfl
theorem midOf_mk (i : In) (t0 : T) : midOf i t0 =
    { t0 with s := s3Of (pre i t0) t0.coll, pos := movePos t0.pos (s3Of (pre i t0) t0.coll).v,
              t784 := if t0.t784 != 0 then t0.t784 - 1 else 0 } := by simp only [midOf]
theorem setLow_coll (k : T) (a b : UInt8) : (setLow k a b).coll = k.coll := rfl
theorem setLow_pos (k : T) (a b : UInt8) : (setLow k a b).pos = (k.pos &&& 0xFFFFFF00) ||| a.toUInt32 := rfl

/-- **One frame's move with the fractions replaced**: on a piece where neither low byte wraps, the frame shifts them
by constants (or clears the speed's fraction). -/
theorem midOf_shift (i : In) (k : T) (p p0 p1 q q0 q1 qr : UInt8)
    (hp0 : p0 ≤ p) (hp1 : p ≤ p1)
    (hq : Zc i k.s = false → q0 ≤ q ∧ q ≤ q1 ∧ qr = q0)
    (hwp : (midOf i (setLow k p0 qr)).pos.toUInt8.toNat + (p1 - p0).toNat ≤ 255)
    (hwf : Zc i k.s = false → (midOf i (setLow k p0 qr)).s.f.toNat + (q1 - q0).toNat ≤ 255) :
    midOf i (setLow k p q) =
      setLow (midOf i (setLow k p0 qr)) ((midOf i (setLow k p0 qr)).pos.toUInt8 + (p - p0))
        (if Zc i k.s then (midOf i (setLow k p0 qr)).s.f else (midOf i (setLow k p0 qr)).s.f + (q - q0)) := by
  rw [midOf_s, setLow_coll] at hwf
  rw [midOf_pos, setLow_coll, setLow_pos] at hwp
  have hs := s3_shift i k p p0 q q0 q1 qr hq hwf
  have hv : (s3Of (pre i (setLow k p q)) k.coll).v = (s3Of (pre i (setLow k p0 qr)) k.coll).v := by
    rw [hs, fset_v]
  have hpos := movePos_low k.pos (s3Of (pre i (setLow k p0 qr)) k.coll).v p p0 p1 hp0 hp1 hwp
  rw [midOf_mk i (setLow k p q), midOf_mk i (setLow k p0 qr)]
  simp only [setLow_coll, setLow_pos]
  rw [hs, fset_v, hpos]
  rfl

theorem tStep_low (m : Map) (i : In) (t0 : T) :
    tStep m i t0 = setLow (tail m i (midOf i t0)) (midOf i t0).pos.toUInt8 (midOf i t0).s.f := by
  rw [tStep_eq, ← tail_setLow, setLow_self]

/-- **A frame with the fractions replaced.** On a piece of a box where neither result's low byte wraps, the frame
moves every state of the piece as it moves the piece's corner, shifted by the same amounts. -/
theorem tStep_shift (m : Map) (i : In) (k : T) (p p0 p1 q q0 q1 qr : UInt8)
    (hp0 : p0 ≤ p) (hp1 : p ≤ p1)
    (hq : Zc i k.s = false → q0 ≤ q ∧ q ≤ q1 ∧ qr = q0)
    (hwp : (tStep m i (setLow k p0 qr)).pos.toUInt8.toNat + (p1 - p0).toNat ≤ 255)
    (hwf : Zc i k.s = false → (tStep m i (setLow k p0 qr)).s.f.toNat + (q1 - q0).toNat ≤ 255) :
    tStep m i (setLow k p q) =
      setLow (tStep m i (setLow k p0 qr)) ((tStep m i (setLow k p0 qr)).pos.toUInt8 + (p - p0))
        (if Zc i k.s then (tStep m i (setLow k p0 qr)).s.f else (tStep m i (setLow k p0 qr)).s.f + (q - q0)) := by
  rw [tStep_low m i (setLow k p0 qr), lowP_setLow, lowF_setLow] at *
  rw [tStep_eq, midOf_shift i k p p0 p1 q q0 q1 qr hp0 hp1 hq hwp hwf, tail_setLow, setLow_setLow]

end Smb.Goal.BonusDP

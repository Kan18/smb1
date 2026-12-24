import Smb.Bound.BonusRangeDPFacts
import Smb.Movement.Launch

/-!
# Bounds for the bonus room's range search: how far right, and how far down, a run can get
-/

namespace Smb.Goal.BonusDP
open Smb Smb.Movement Smb.Goal.BonusRoom

/-- A 24-bit position, signed. -/
def sq (p : UInt32) : Int := if p.toNat < 2 ^ 23 then (p.toNat : Int) else (p.toNat : Int) - 2 ^ 24

/-- A speed, signed. -/
def sv (v : UInt8) : Int := if v < 0x80 then (v.toNat : Int) else (v.toNat : Int) - 256

theorem movePos_eq (p : UInt32) (v : UInt8) :
    movePos p v = (p + (if v < 0x80 then 16 * v.toUInt32 else 16 * v.toUInt32 + 0xFFFFF000)) % 0x1000000 := by
  unfold movePos; split <;> bv_decide

theorem sq_movePos (p : UInt32) (v : UInt8) (hp : p.toNat < 2 ^ 24) (h1 : -(2 ^ 22) ≤ sq p) (h2 : sq p ≤ 2 ^ 22) :
    sq (movePos p v) = sq p + 16 * sv v := by
  rw [movePos_eq]
  have hv := v.toNat_lt
  unfold sq sv at *
  have e1 : (16 : UInt32).toNat = 16 := rfl
  have e2 : (0x1000000 : UInt32).toNat = 0x1000000 := rfl
  have e3 : (0xFFFFF000 : UInt32).toNat = 0xFFFFF000 := rfl
  split <;> simp only [UInt32.toNat_mod, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, e1, e2, e3] at * <;>
    split <;> split at h1 <;> split at h2 <;> split <;> omega

theorem and_mask (x : UInt32) : x &&& 0xFFFFFF = x % 0x1000000 := by bv_decide

theorem sq_plus (p : UInt32) (h1 : -(2 ^ 22) ≤ sq p) (h2 : sq p ≤ 2 ^ 22) (hp : p.toNat < 2 ^ 24) :
    sq ((p + 0x100) &&& 0xFFFFFF) = sq p + 256 := by
  rw [and_mask]
  have e2 : (0x1000000 : UInt32).toNat = 0x1000000 := rfl
  have e3 : (0x100 : UInt32).toNat = 0x100 := rfl
  unfold sq at *
  simp only [UInt32.toNat_mod, UInt32.toNat_add, e2, e3] at *
  split <;> split at h1 <;> split at h2 <;> omega

theorem sq_minus (p : UInt32) (h1 : -(2 ^ 22) ≤ sq p) (h2 : sq p ≤ 2 ^ 22) (hp : p.toNat < 2 ^ 24) :
    sq ((p - 0x100) &&& 0xFFFFFF) = sq p - 256 := by
  rw [and_mask, show p - 0x100 = p + 0xFFFFFF00 by bv_decide]
  have e2 : (0x1000000 : UInt32).toNat = 0x1000000 := rfl
  have e3 : (0xFFFFFF00 : UInt32).toNat = 0xFFFFFF00 := rfl
  unfold sq at *
  simp only [UInt32.toNat_mod, UInt32.toNat_add, e2, e3] at *
  split <;> split at h1 <;> split at h2 <;> omega

theorem lt24_mask (x : UInt32) : (x &&& 0xFFFFFF).toNat < 2 ^ 24 := by
  rw [and_mask, UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)

/-! ## Where a frame leaves the position and the speed -/

/-- One wall push at most: the position by a pixel back, the speed to 0. -/
def PV (p : UInt32) (v : UInt8) (p' : UInt32) (v' : UInt8) : Prop :=
  (p' = p ∧ v' = v) ∨ (v' = 0 ∧ p' = (p + 0x100) &&& 0xFFFFFF ∧ (v = 0 ∨ 0x80 ≤ v)) ∨
    (v' = 0 ∧ p' = (p - 0x100) &&& 0xFFFFFF ∧ v < 0x80)

theorem v80a (v : UInt8) (h : (v &&& 0x80 == 0) = true) : v < 0x80 := by
  simp only [beq_iff_eq] at h; bv_decide
theorem v80b (v : UInt8) (h : (v &&& 0x80 != 0 || v == 0) = true) : v = 0 ∨ 0x80 ≤ v := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rcases h with h | h
  · right; bv_decide
  · exact Or.inl h

theorem impede_PV (t : T) (d : UInt8) : PV t.pos t.s.v (impede t d).pos (impede t d).s.v := by
  unfold impede PV
  dsimp only
  split
  · split
    · rename_i h; exact Or.inr (Or.inr ⟨rfl, rfl, v80a _ h⟩)
    · exact Or.inl ⟨rfl, rfl⟩
  · split
    · rename_i h; exact Or.inr (Or.inl ⟨rfl, rfl, v80b _ h⟩)
    · exact Or.inl ⟨rfl, rfl⟩

/-- What `collide` may do to the vertical cells: keep them, land (`Y` down to its tile), or stop a rise. -/
def VY (t r : T) : Prop :=
  r.yh = t.yh ∧ r.s.ysub = t.s.ysub ∧ (r.s.y = t.s.y ∨ r.s.y = t.s.y &&& 0xF0) ∧ r.s.g = t.s.g ∧ r.s.gfall = t.s.gfall ∧
    ((r.s.vy = t.s.vy ∧ r.s.vf = t.s.vf) ∨ r.s.vy = 1 ∨ r.s.vy = 0)

theorem VY_refl (t : T) : VY t t := ⟨rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem VY_trans {t u r : T} (h1 : VY t u) (h2 : VY u r) : VY t r := by
  obtain ⟨a1, b1, c1, d1, e1, f1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, ?_, d2.trans d1, e2.trans e1, ?_⟩
  · rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c2, c1]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · right; bv_decide
  · rcases f2 with ⟨f2, g2⟩ | f2 | f2
    · rcases f1 with ⟨f1, g1⟩ | f1 | f1
      · exact Or.inl ⟨f2.trans f1, g2.trans g1⟩
      · exact Or.inr (Or.inl (f2.trans f1))
      · exact Or.inr (Or.inr (f2.trans f1))
    · exact Or.inr (Or.inl f2)
    · exact Or.inr (Or.inr f2)

/-- A piece that leaves the position and the speed. -/
def Keep (t r : T) : Prop := r.pos = t.pos ∧ r.s.v = t.s.v ∧ VY t r

/-- A piece that pushes once at most. -/
def Push (t r : T) : Prop := PV t.pos t.s.v r.pos r.s.v ∧ VY t r

theorem keep_push {t u r : T} (h1 : Keep t u) (h2 : Push u r) : Push t r := by
  obtain ⟨p1, v1, y1⟩ := h1
  obtain ⟨p2, y2⟩ := h2
  rw [p1, v1] at p2
  exact ⟨p2, VY_trans y1 y2⟩

theorem c1_keep (t : T) : Keep t (c1 t) := by
  unfold c1; split <;> exact ⟨rfl, rfl, VY_refl _⟩ <;> exact ⟨rfl, rfl, VY_refl _⟩

theorem cColl_keep (t : T) : Keep t (cColl t) := ⟨rfl, rfl, VY_refl _⟩

theorem headCheck_keep (m : Map) (t : T) : Keep t (headCheck m t) := by
  have : headCheck m t = t ∨ headCheck m t = { t with s := { t.s with vy := 1 } } ∨
      headCheck m t = { t with t784 := 0x10, s := { t.s with vy := 0 } } := by
    unfold headCheck; dsimp only
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  rcases this with h | h | h <;> rw [h]
  · exact ⟨rfl, rfl, VY_refl _⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, Or.inr (Or.inr rfl)⟩

theorem cFeet_keep (m : Map) (d : Bool) (t t4 : T) (h : cFeet m d t = some t4) : Keep t t4 := by
  rcases cFeet_cases m d t with h' | h' | h' | ⟨e, _, h'⟩ <;> rw [h'] at h <;> cases h
  · exact ⟨rfl, rfl, VY_refl _⟩
  · exact ⟨rfl, rfl, VY_refl _⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, Or.inr (Or.inr rfl)⟩

theorem impede_push (t : T) (d : UInt8) : Push t (impede t d) := by
  refine ⟨impede_PV t d, ?_⟩
  unfold impede; dsimp only
  split <;> (try split) <;> exact VY_refl _

theorem push_refl (t : T) : Push t t := ⟨Or.inl ⟨rfl, rfl⟩, VY_refl _⟩

theorem sideHit_push (t : T) (c d : UInt8) : Push t (sideHit t c d) := by
  unfold sideHit; dsimp only
  split
  · exact push_refl _
  · split
    · split
      · exact ⟨Or.inl ⟨rfl, rfl⟩, VY_refl _⟩
      · exact push_refl _
    · split
      · exact push_refl _
      · split
        · exact keep_push ⟨rfl, rfl, VY_refl _⟩ (impede_push _ _)
        · exact impede_push _ _

theorem cSides_push (m : Map) (t : T) : Push t (cSides m t) := by
  unfold cSides
  split
  · exact sideHit_push _ _ _
  · split
    · exact sideHit_push _ _ _
    · exact push_refl _

theorem cAfter_push (m : Map) (d : Bool) (t : T) : Push t (cAfter m d t) := by
  unfold cAfter
  split
  · exact impede_push _ _
  · rename_i t4 h4
    have hk := cFeet_keep m d t t4 h4
    split
    · exact keep_push hk (push_refl _)
    · exact keep_push hk (cSides_push _ _)

theorem keep_trans {t u r : T} (h1 : Keep t u) (h2 : Keep u r) : Keep t r :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, VY_trans h1.2.2 h2.2.2⟩

theorem collide_push (m : Map) (d : Bool) (t : T) : Push t (collide m d t) := by
  rw [collide_eq]
  have k1 := c1_keep t
  have k2 := keep_trans k1 (cColl_keep _)
  have k3 := keep_trans k2 (headCheck_keep m _)
  split
  · exact keep_push k1 (push_refl _)
  · split
    · exact keep_push k2 (push_refl _)
    · exact keep_push k3 (cAfter_push _ _ _)

/-! ## A frame's speed and position -/

/-- A speed's positive part. -/
def pvU (v : UInt8) : UInt8 := if v < 0x80 then v else 0
def pvN (v : UInt8) : Nat := if v < 0x80 then v.toNat else 0

theorem pvN_eq (v : UInt8) : pvN v = (pvU v).toNat := by unfold pvN pvU; split <;> rfl

/-- Friction raises the positive part by 2 at most, to `$28` at most. -/
def vstep (v v' : UInt8) : Prop := speedOk v' = true ∧ pvU v' ≤ pvU v + 2 ∧ pvU v' ≤ 40

theorem rightV_step (v f lo hi maxr : UInt8) (hv : speedOk v = true) (hh : hi ≤ 1) (hm : maxr = 0x28 ∨ maxr = 0x18 ∨ maxr = 0x10) :
    vstep v (rightV v f lo hi maxr) := by
  refine ⟨rightV_ok v f lo hi maxr hv hh hm, ?_⟩
  simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at hv
  have hc : (if f.toUInt16 + lo.toUInt16 > 255 then (1 : UInt8) else 0) ≤ 1 := by split <;> decide
  unfold rightV pvU
  generalize (if f.toUInt16 + lo.toUInt16 > 255 then (1 : UInt8) else 0) = c at hc ⊢
  dsimp only
  rcases hm with rfl | rfl | rfl <;> bv_decide

theorem leftV_step (v f lo hi maxl : UInt8) (hv : speedOk v = true) (hh : hi ≤ 1) (hm : maxl = 0xD8 ∨ maxl = 0xE8 ∨ maxl = 0xF0) :
    vstep v (leftV v f lo hi maxl) := by
  refine ⟨leftV_ok v f lo hi maxl hv hh hm, ?_⟩
  simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at hv
  have hc : (if f < lo then (1 : UInt8) else 0) ≤ 1 := by split <;> decide
  unfold leftV pvU
  generalize (if f < lo then (1 : UInt8) else 0) = c at hc ⊢
  dsimp only
  rcases hm with rfl | rfl | rfl <;> bv_decide

theorem vstep_refl (v : UInt8) (hv : speedOk v = true) : vstep v v := by
  refine ⟨hv, ?_⟩
  simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at hv
  unfold pvU; bv_decide

theorem tFriction_step (lr jl maxr maxl : UInt8) (add : UInt16) (s : S) (hv : speedOk s.v = true)
    (hh : (add >>> 8).toUInt8 ≤ 1) (hr : maxr = 0x28 ∨ maxr = 0x18 ∨ maxr = 0x10) (hl : maxl = 0xD8 ∨ maxl = 0xE8 ∨ maxl = 0xF0) :
    vstep s.v (tFriction lr jl maxr maxl add s).v := by
  unfold tFriction; dsimp only
  split
  · split
    · exact rightV_step _ _ _ _ _ hv hh hr
    · split
      · exact leftV_step _ _ _ _ _ hv hh hl
      · exact vstep_refl _ hv
  · exact vstep_refl _ hv

theorem routine_v (rawlr lr a : UInt8) (i : In) (s : S) : (routine rawlr lr a i s).v = s.v ∨ (routine rawlr lr a i s).v = 0 := by
  unfold routine
  split
  · exact skid_v _ _ _
  · left; repeat' split
    all_goals rfl

/-- The speed after friction. -/
theorem s3_step (i : In) (t : T) (hv : speedOk t.s.v = true) : vstep t.s.v (s3Of (pre i t) t.coll).v := by
  have hs2 : (pre i t).s2.v = t.s.v ∨ (pre i t).s2.v = 0 := by
    unfold pre s1Of; dsimp only
    rcases routine_v (rawlrOf i) (lrOf i t.s) (aOf i) i (timerSet (lrOf i t.s) i.b (jumpStart (aOf i) { t.s with t783 := if t.s.t783 != 0 then t.s.t783 - 1 else 0 })) with h | h
    · rw [h, timerSet_v, jumpStart_v]; exact Or.inl rfl
    · exact Or.inr h
  have hok : speedOk (pre i t).s2.v = true := by rcases hs2 with h | h <;> rw [h]; exact hv; decide
  have hst := tFriction_step (pre i t).lr ((pre i t).lr &&& t.coll) (pre i t).maxr (pre i t).maxl (pre i t).add (pre i t).s2 hok
    (by unfold pre; exact add_hi _ _) (by unfold pre; exact tbl3_r _) (by unfold pre; exact tbl3_l _)
  unfold s3Of
  rw [setMove_v]
  refine ⟨hst.1, ?_, hst.2.2⟩
  have := hst.2.1
  rcases hs2 with h | h <;> rw [h] at this
  · exact this
  · simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at hv
    unfold pvU at this ⊢; revert this; bv_decide


theorem tFall_v (t : T) : (tFall t).s.v = t.s.v := by
  unfold tFall
  by_cases h : (t.s.st != 0) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
theorem setPrevA_v (i : In) (t : T) : (setPrevA i t).s.v = t.s.v := rfl

theorem midOf_pos_eq (i : In) (t : T) : (midOf i t).pos = movePos t.pos (midOf i t).s.v := by
  rw [midOf_mk]

/-- The frame's push, from the state after the move. -/
theorem tStep_push (i : In) (t : T) :
    PV (midOf i t).pos (midOf i t).s.v (tStep bonusMap i t).pos (tStep bonusMap i t).s.v := by
  rw [tStep_eq]; unfold tail
  have h := collide_push bonusMap i.down (setPrevA i (tFall (midOf i t)))
  have e1 : (setPrevA i (tFall (midOf i t))).pos = (midOf i t).pos := by rw [setPrevA_pos, tFall_pos]
  have e2 : (setPrevA i (tFall (midOf i t))).s.v = (midOf i t).s.v := by
    rw [setPrevA_v, tFall_v]
  rw [← e1, ← e2]; exact h.1

theorem movePos_lt (p : UInt32) (v : UInt8) : (movePos p v).toNat < 2 ^ 24 := by
  rw [movePos_eq, UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)

theorem speedOk_sv (v : UInt8) (h : speedOk v = true) : -40 ≤ sv v ∧ sv v ≤ 40 ∧ sv v ≤ pvN v ∧
    ((v = 0 ∨ 0x80 ≤ v) → sv v ≤ 0) ∧ (v < 0x80 → 0 ≤ sv v) := by
  simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold sv pvN
  have := v.toNat_lt
  rcases h with h | h <;> rw [UInt8.le_iff_toNat_le] at h <;> simp only [UInt8.toNat_ofNat] at h <;>
    split <;> rename_i h' <;> rw [UInt8.lt_iff_toNat_lt] at h' <;> simp only [UInt8.toNat_ofNat] at h' <;>
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> intro h'' <;>
    (try rcases h'' with h'' | h'') <;> (try subst h'') <;> (try rw [UInt8.le_iff_toNat_le] at h'') <;>
    (try rw [UInt8.lt_iff_toNat_lt] at h'') <;> simp_all <;> omega

/-- **One frame, horizontally**: the speed rises by 2 at most, and the position by its speed or by a pixel. -/
theorem x_step (i : In) (t : T) (hv : speedOk t.s.v = true) (hp : t.pos.toNat < 2 ^ 24)
    (h1 : -(2 ^ 22) + 640 ≤ sq t.pos) (h2 : sq t.pos ≤ 2 ^ 22 - 640) :
    pvN (midOf i t).s.v ≤ pvN t.s.v + 2 ∧ pvN (midOf i t).s.v ≤ 40 ∧ speedOk (tStep bonusMap i t).s.v = true ∧
      pvN (tStep bonusMap i t).s.v ≤ pvN (midOf i t).s.v ∧ (tStep bonusMap i t).pos.toNat < 2 ^ 24 ∧
      sq (midOf i t).pos ≤ sq t.pos + 16 * pvN (midOf i t).s.v ∧
      sq (tStep bonusMap i t).pos ≤ sq t.pos + max (16 * pvN (midOf i t).s.v) 256 ∧
      sq t.pos - 640 ≤ sq (tStep bonusMap i t).pos := by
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
  have hpush := tStep_push i t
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

/-! ## The ramp -/

/-- Some run of at most `n` frames, through states that fire nothing, fires the side pipe on its last. -/
def CanFire : Nat → T → Prop
  | 0, _ => False
  | n + 1, t => ∃ x : In, (tStep bonusMap x t).evt = 1 ∨ ((tStep bonusMap x t).evt = 0 ∧ CanFire n (tStep bonusMap x t))

theorem go_mono (n : Nat) : ∀ a b, a ≤ b → rampOf.go a n ≤ rampOf.go b n := by
  induction n with
  | zero => intro a b _; simp [rampOf.go]
  | succ n ih =>
    intro a b h
    simp only [rampOf.go]
    have := ih (min (a + 2) 40) (min (b + 2) 40) (by omega)
    omega

theorem pixel_pos (t : T) (h1 : 195 ≤ t.pixel) (h2 : t.pixel ≤ 221) : 195 * 256 ≤ t.pos.toNat ∧ t.pos.toNat < 222 * 256 := by
  unfold T.pixel at h1 h2
  rw [UInt32.toNat_shiftRight] at h1 h2
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow] at h1 h2
  omega

/-- **The ramp bounds a run's progress**: from a state with room on both sides, a run that fires the side pipe within
`n` frames starts within the ramp of `X` 195. -/
theorem x_claim (n : Nat) : ∀ t : T, t.evt = 0 → speedOk t.s.v = true → t.pos.toNat < 2 ^ 24 →
    -(2 ^ 22) + 640 * n ≤ sq t.pos → sq t.pos ≤ 2 ^ 22 - 640 * n → CanFire n t →
    (need : Int) ≤ sq t.pos + rampOf.go (pvN t.s.v) n := by
  induction n with
  | zero => intro t _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro t he hv hp h1 h2 hc
    obtain ⟨x, hx⟩ := hc
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := x_step x t hv hp (by omega) (by omega)
    have hgo : rampOf.go (pvN t.s.v) (n + 1) =
        max (min (pvN t.s.v + 2) 40 * 16) 256 + rampOf.go (min (pvN t.s.v + 2) 40) n := rfl
    rw [hgo]
    rcases hx with hx | ⟨hx0, hx⟩
    · obtain ⟨e1, e2, _, _⟩ := event_pos x t he hx
      obtain ⟨p1, p2⟩ := pixel_pos _ e1 e2
      have : sq (midOf x t).pos = (midOf x t).pos.toNat := by unfold sq; split <;> omega
      have := go_mono n 0 (min (pvN t.s.v + 2) 40) (Nat.zero_le _)
      unfold need; omega
    · have := ih _ hx0 a3 a5 (by omega) (by omega) hx
      have := go_mono n (pvN (tStep bonusMap x t).s.v) (min (pvN t.s.v + 2) 40) (by omega)
      omega

/-! ## The fall -/

/-- What the vertical speed can be: falling, at most `$47F`, or `$50F` under the strongest gravity (the clamp only
catches a fraction of `$80` or more); rising, at most a jump's `$FB00`. -/
def velOk (vy vf g gfall : UInt8) : Bool :=
  (gfall == 0x28 || gfall == 0x60 || gfall == 0x70 || gfall == 0x90) && g ≤ 0x90 &&
    (if vy < 0x80 then (vy < 4 || (vy == 4 && vf < 0x80) || (gfall == 0x90 && vy == 5 && vf < 0x10)) else 0xFB ≤ vy)

def VelInv (s : S) : Prop := velOk s.vy s.vf s.g s.gfall = true

/-- `ImposeGravity`'s speed, with the clamp. -/
def fallCl (vy vf g : UInt8) : Bool :=
  ((((vy.toUInt32 <<< 8) ||| vf.toUInt32) + g.toUInt32) >>> 8).toUInt8 - 4 &&& 0x80 == 0 &&
    (((vy.toUInt32 <<< 8) ||| vf.toUInt32) + g.toUInt32).toUInt8 ≥ 0x80
def fallVy (vy vf g : UInt8) : UInt8 :=
  if fallCl vy vf g then 4 else ((((vy.toUInt32 <<< 8) ||| vf.toUInt32) + g.toUInt32) >>> 8).toUInt8
def fallVf (vy vf g : UInt8) : UInt8 :=
  if fallCl vy vf g then 0 else (((vy.toUInt32 <<< 8) ||| vf.toUInt32) + g.toUInt32).toUInt8

theorem fallV_ok (vy vf g gfall : UInt8) (h : velOk vy vf g gfall = true) (hg : vy < 0x80 → g = gfall) :
    velOk (fallVy vy vf g) (fallVf vy vf g) g gfall = true := by
  unfold velOk fallVy fallVf fallCl at *
  revert h hg
  bv_decide

/-- The vertical cells a piece keeps. -/
def VKeep (s r : S) : Prop := r.y = s.y ∧ r.ysub = s.ysub ∧ r.vy = s.vy ∧ r.vf = s.vf ∧ r.g = s.g ∧ r.gfall = s.gfall ∧ r.st = s.st

theorem VKeep_refl (s : S) : VKeep s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tFriction_vkeep (lr jl maxr maxl : UInt8) (add : UInt16) (s : S) : VKeep s (tFriction lr jl maxr maxl add s) := by
  unfold tFriction; dsimp only
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact VKeep_refl _

theorem setMove_vkeep (s : S) : VKeep s (setMove s) := by
  unfold setMove; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem timerSet_vkeep (lr : UInt8) (b : Bool) (s : S) : VKeep s (timerSet lr b s) := by
  unfold timerSet; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem skid_vkeep (mask lr : UInt8) (s : S) : VKeep s (skid mask lr s) := by
  unfold skid; dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tbl5_g (n : Nat) : tbl5 0x20 0x20 0x1E 0x28 0x28 n ≤ 0x90 := by
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => simp only [tbl5]; decide
theorem tbl5_gfall (n : Nat) : (tbl5 0x70 0x70 0x60 0x90 0x90 n == 0x60 || tbl5 0x70 0x70 0x60 0x90 0x90 n == 0x70 ||
    tbl5 0x70 0x70 0x60 0x90 0x90 n == 0x90) = true := by
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => simp only [tbl5]; decide
theorem tbl5_vy (n : Nat) : 0xFB ≤ tbl5 0xFC 0xFC 0xFC 0xFB 0xFB n := by
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => simp only [tbl5]; decide

/-- A jump: the speed and gravity are a jump's, `ysub` cleared. -/
theorem jumpStart_vert (a : UInt8) (s : S) (h : VelInv s) :
    VelInv (jumpStart a s) ∧ (jumpStart a s).y = s.y ∧ ((jumpStart a s).ysub = s.ysub ∨ (jumpStart a s).ysub = 0) := by
  unfold jumpStart; dsimp only
  split
  · refine ⟨?_, rfl, Or.inr rfl⟩
    unfold VelInv velOk
    have h1 := tbl5_g (jumpClass s.abs)
    have h2 := tbl5_gfall (jumpClass s.abs)
    have h3 := tbl5_vy (jumpClass s.abs)
    revert h1 h2 h3
    generalize tbl5 0x20 0x20 0x1E 0x28 0x28 (jumpClass s.abs) = g
    generalize tbl5 0x70 0x70 0x60 0x90 0x90 (jumpClass s.abs) = gf
    generalize tbl5 0xFC 0xFC 0xFC 0xFB 0xFB (jumpClass s.abs) = vy
    intro h1 h2 h3
    simp only at *
    revert h1 h2 h3; bv_decide
  · exact ⟨h, rfl, Or.inl rfl⟩

/-- `routine` sets `g` from `gfall` whenever Mario falls in the air. -/
theorem routine_vert (rawlr lr a : UInt8) (i : In) (s : S) (h : VelInv s) :
    VelInv (routine rawlr lr a i s) ∧ (routine rawlr lr a i s).y = s.y ∧ (routine rawlr lr a i s).ysub = s.ysub ∧
      (routine rawlr lr a i s).st = s.st ∧ (routine rawlr lr a i s).vy = s.vy ∧ (routine rawlr lr a i s).vf = s.vf ∧
      (s.st ≠ 0 → s.vy < 0x80 → (routine rawlr lr a i s).g = s.gfall) := by
  have hg : ∀ s' : S, s'.vy = s.vy → s'.vf = s.vf → s'.gfall = s.gfall → s'.g = s.gfall → VelInv s' := by
    intro s' a1 a2 a3 a4
    unfold VelInv velOk at *; rw [a1, a2, a3, a4]
    revert h; bv_decide
  unfold routine
  split
  · rename_i h0
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := skid_vkeep (rawlr ||| (if i.b then 0x40 else 0) ||| (if i.other || i.down then 0x20 else 0)) lr s
    refine ⟨?_, b1, b2, b7, b3, b4, ?_⟩
    · unfold VelInv at *; rw [b3, b4, b5, b6]; exact h
    · intro h1; simp only [beq_iff_eq] at h0; exact absurd h0 h1
  · split
    · split
      · exact ⟨hg _ rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      · rename_i hc
        refine ⟨h, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro _ hv
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        exact absurd (And.intro (Or.inl hv) (Or.inl hv)) hc
    · exact ⟨hg _ rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem VKeep_trans {a b c : S} (h1 : VKeep a b) (h2 : VKeep b c) : VKeep a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem VelInv_keep {a b : S} (h : VKeep a b) (ha : VelInv a) : VelInv b := by
  obtain ⟨-, -, a3, a4, a5, a6, -⟩ := h
  unfold VelInv at *; rw [a3, a4, a5, a6]; exact ha

theorem pre_vert (i : In) (t : T) (h : VelInv t.s) :
    VelInv (pre i t).s2 ∧ (pre i t).s2.y = t.s.y ∧ ((pre i t).s2.ysub = t.s.ysub ∨ (pre i t).s2.ysub = 0) ∧
      ((pre i t).s2.st ≠ 0 → (pre i t).s2.vy < 0x80 → (pre i t).s2.g = (pre i t).s2.gfall) := by
  have e : (pre i t).s2 = routine (rawlrOf i) (lrOf i t.s) (aOf i) i (timerSet (lrOf i t.s) i.b (s1Of i t.s)) := rfl
  have e1 : s1Of i t.s = jumpStart (aOf i) { t.s with t783 := if t.s.t783 != 0 then t.s.t783 - 1 else 0 } := rfl
  obtain ⟨j1, j2, j3⟩ := jumpStart_vert (aOf i) { t.s with t783 := if t.s.t783 != 0 then t.s.t783 - 1 else 0 } h
  rw [← e1] at j1 j2 j3
  have tk := timerSet_vkeep (lrOf i t.s) i.b (s1Of i t.s)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
    routine_vert (rawlrOf i) (lrOf i t.s) (aOf i) i (timerSet (lrOf i t.s) i.b (s1Of i t.s)) (VelInv_keep tk j1)
  rw [e]
  refine ⟨r1, by rw [r2, tk.1, j2], by rw [r3, tk.2.1]; exact j3, ?_⟩
  intro hst hvy
  rw [r4] at hst; rw [r5] at hvy
  rw [r7 hst hvy]
  -- `routine` keeps `gfall`
  unfold routine; split
  · exact ((skid_vkeep _ _ _).2.2.2.2.2.1).symm
  · split
    · split <;> rfl
    · rfl

theorem midOf_vert (i : In) (t : T) (h : VelInv t.s) :
    VelInv (midOf i t).s ∧ (midOf i t).yh = t.yh ∧ (midOf i t).s.y = t.s.y ∧
      ((midOf i t).s.ysub = t.s.ysub ∨ (midOf i t).s.ysub = 0) ∧
      ((midOf i t).s.st ≠ 0 → (midOf i t).s.vy < 0x80 → (midOf i t).s.g = (midOf i t).s.gfall) := by
  have e : (midOf i t).s = s3Of (pre i t) t.coll := by rw [midOf_mk]
  have k : VKeep (pre i t).s2 (s3Of (pre i t) t.coll) := VKeep_trans (tFriction_vkeep _ _ _ _ _ _) (setMove_vkeep _)
  obtain ⟨p1, p2, p3, p4⟩ := pre_vert i t h
  rw [e]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  refine ⟨VelInv_keep ⟨k1, k2, k3, k4, k5, k6, k7⟩ p1, by rw [midOf_mk], by rw [k1, p2], by rw [k2]; exact p3, ?_⟩
  intro hst hvy
  rw [k7] at hst; rw [k3] at hvy
  rw [k5, k6]; exact p4 hst hvy

/-- The 24-bit height, `$B5` `$CE` `$416`, and signed. -/
def Y24 (t : T) : Nat := t.yh.toNat * 65536 + t.s.y.toNat * 256 + t.s.ysub.toNat
def sy (t : T) : Int := if Y24 t < 2 ^ 23 then (Y24 t : Int) else (Y24 t : Int) - 2 ^ 24

theorem Y24_lt (t : T) : Y24 t < 2 ^ 24 := by
  unfold Y24; have := t.yh.toNat_lt; have := t.s.y.toNat_lt; have := t.s.ysub.toNat_lt; omega

def fallNp (yh y ysub vy vf : UInt8) : UInt32 :=
  ((yh.toUInt32 <<< 16) ||| (y.toUInt32 <<< 8) ||| ysub.toUInt32) +
    (((if vy < 0x80 then vy.toUInt32 else vy.toUInt32 ||| 0xFFFFFF00) <<< 8) ||| vf.toUInt32)

theorem fallNp_split (yh y ysub vy vf : UInt8) :
    fallNp yh y ysub vy vf = ((yh.toUInt32 <<< 16) + (y.toUInt32 <<< 8) + ysub.toUInt32) +
      ((vy.toUInt32 <<< 8) + vf.toUInt32 + (if vy < 0x80 then 0 else 0xFFFF0000)) := by
  unfold fallNp; split <;> bv_decide

/-- The new height is the old one plus the speed, on 24 bits. -/
theorem fallNp_nat (yh y ysub vy vf : UInt8) :
    (fallNp yh y ysub vy vf >>> 16).toUInt8.toNat * 65536 + (fallNp yh y ysub vy vf >>> 8).toUInt8.toNat * 256 +
      (fallNp yh y ysub vy vf).toUInt8.toNat =
    (yh.toNat * 65536 + y.toNat * 256 + ysub.toNat + vy.toNat * 256 + vf.toNat +
      (if vy < 0x80 then 0 else 0xFFFF0000)) % 0x1000000 := by
  have h1 := yh.toNat_lt; have h2 := y.toNat_lt; have h3 := ysub.toNat_lt; have h4 := vy.toNat_lt; have h5 := vf.toNat_lt
  have hn : (fallNp yh y ysub vy vf).toNat = (yh.toNat * 65536 + y.toNat * 256 + ysub.toNat + vy.toNat * 256 + vf.toNat +
      (if vy < 0x80 then 0 else 0xFFFF0000)) % 2 ^ 32 := by
    rw [fallNp_split]
    simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
      show (16 : UInt32).toNat % 32 = 16 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl]
    split <;> simp only [show (0 : UInt32).toNat = 0 from rfl, show (0xFFFF0000 : UInt32).toNat = 0xFFFF0000 from rfl] <;>
      omega
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow, hn]
  split <;> omega

theorem tFall_eq (X : T) (h : X.s.st ≠ 0) : tFall X =
    { X with yh := (fallNp X.yh X.s.y X.s.ysub X.s.vy X.s.vf >>> 16).toUInt8,
             s := { X.s with ysub := (fallNp X.yh X.s.y X.s.ysub X.s.vy X.s.vf).toUInt8,
                             y := (fallNp X.yh X.s.y X.s.ysub X.s.vy X.s.vf >>> 8).toUInt8,
                             vy := fallVy X.s.vy X.s.vf X.s.g, vf := fallVf X.s.vy X.s.vf X.s.g } } := by
  have h' : (X.s.st != 0) = true := by simpa using h
  unfold tFall
  simp only [h', ↓reduceIte]
  rfl

theorem velOk_low (vy vf g gfall vy' vf' : UInt8) (h : velOk vy vf g gfall = true) (h' : vy' = 0 ∨ vy' = 1) :
    velOk vy' vf' g gfall = true := by
  unfold velOk at *; rcases h' with rfl | rfl <;> revert h <;> bv_decide

theorem velOk_bounds (vy vf g gfall : UInt8) (h : velOk vy vf g gfall = true) :
    (vy < 0x80 → vy.toNat * 256 + vf.toNat ≤ 0x50F) ∧ (¬ vy < 0x80 → 0xFB ≤ vy.toNat) := by
  have hw : (vy < 0x80 → vy.toUInt16 * 256 + vf.toUInt16 ≤ 0x50F) ∧ (¬ vy < 0x80 → 0xFB ≤ vy) := by
    unfold velOk at h; revert h; bv_decide
  have e : (vy.toUInt16 * 256 + vf.toUInt16).toNat = vy.toNat * 256 + vf.toNat := by
    have := vy.toNat_lt; have := vf.toNat_lt
    rw [UInt16.toNat_add, UInt16.toNat_mul]; simp only [UInt8.toNat_toUInt16, show (256 : UInt16).toNat = 256 from rfl]
    omega
  constructor
  · intro hl; have := UInt16.le_iff_toNat_le.mp (hw.1 hl); rw [e] at this; exact this
  · intro hl; exact UInt8.le_iff_toNat_le.mp (hw.2 hl)

theorem tFall_Y (X : T) (hst : X.s.st ≠ 0) :
    Y24 (tFall X) = (Y24 X + X.s.vy.toNat * 256 + X.s.vf.toNat + (if X.s.vy < 0x80 then 0 else 0xFFFF0000)) % 0x1000000 := by
  rw [tFall_eq X hst]
  have e := fallNp_nat X.yh X.s.y X.s.ysub X.s.vy X.s.vf
  unfold Y24
  exact e

theorem tFall_vel (X : T) (hst : X.s.st ≠ 0) :
    (tFall X).s.vy = fallVy X.s.vy X.s.vf X.s.g ∧ (tFall X).s.vf = fallVf X.s.vy X.s.vf X.s.g ∧
      (tFall X).s.g = X.s.g ∧ (tFall X).s.gfall = X.s.gfall := by
  rw [tFall_eq X hst]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem tFall_vert (X : T) (h : VelInv X.s) (hg : X.s.st ≠ 0 → X.s.vy < 0x80 → X.s.g = X.s.gfall)
    (b1 : -(2 ^ 22) ≤ sy X) (b2 : sy X ≤ 2 ^ 22) :
    VelInv (tFall X).s ∧ sy (tFall X) ≤ sy X + 0x50F ∧ sy X - 0x500 ≤ sy (tFall X) := by
  by_cases hst : X.s.st = 0
  · have : tFall X = X := by
      unfold tFall; simp only [hst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [this]; exact ⟨h, by omega, by omega⟩
  obtain ⟨f1, f2, f3, f4⟩ := tFall_vel X hst
  have hv : VelInv (tFall X).s := by
    unfold VelInv; rw [f1, f2, f3, f4]; exact fallV_ok _ _ _ _ h (hg hst)
  have hY := tFall_Y X hst
  obtain ⟨vb1, vb2⟩ := velOk_bounds _ _ _ _ h
  have := X.s.vy.toNat_lt; have := X.s.vf.toNat_lt; have := Y24_lt X
  refine ⟨hv, ?_, ?_⟩ <;>
  · by_cases hl : X.s.vy < 0x80
    · have := vb1 hl
      simp only [hl, ↓reduceIte] at hY
      unfold sy at b1 b2 ⊢; rw [hY]
      split <;> split at b1 <;> split at b2 <;> omega
    · have := vb2 hl
      simp only [hl, ↓reduceIte] at hY
      unfold sy at b1 b2 ⊢; rw [hY]
      split <;> split at b1 <;> split at b2 <;> omega

theorem andF0_fin : ∀ n : Fin 256, n.val - 15 ≤ (n.val &&& 0xF0) ∧ (n.val &&& 0xF0) ≤ n.val := by native_decide

theorem and_F0 (y : UInt8) : y.toNat - 15 ≤ (y &&& 0xF0).toNat ∧ (y &&& 0xF0).toNat ≤ y.toNat := by
  rw [UInt8.toNat_and]; exact andF0_fin ⟨y.toNat, y.toNat_lt⟩

/-- **One frame, vertically**: the speed's invariant holds, and the height drops (`Y` grows) by `$50F` at most. -/
theorem y_step (i : In) (t : T) (h : VelInv t.s) (b1 : -(2 ^ 22) + 0x1600 ≤ sy t) (b2 : sy t ≤ 2 ^ 22 - 0x1600) :
    VelInv (tStep bonusMap i t).s ∧ sy (tFall (midOf i t)) ≤ sy t + 0x50F ∧
      sy (tStep bonusMap i t) ≤ sy t + 0x50F ∧ sy t - 0x1600 ≤ sy (tStep bonusMap i t) := by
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
  rw [tStep_eq]; unfold tail
  obtain ⟨-, hvy⟩ := collide_push bonusMap i.down (setPrevA i (tFall (midOf i t)))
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
  generalize collide bonusMap i.down (setPrevA i F) = r at v1 v2 v3 v4 v5 v6 ⊢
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

/-- **The fall bounds a run's descent**: a run that fires the side pipe within `n` frames starts within `vcap` a frame
of the floor's `Y` 176. -/
theorem y_claim (n : Nat) : ∀ t : T, t.evt = 0 → VelInv t.s →
    -(2 ^ 22) + 0x1600 * n ≤ sy t → sy t ≤ 2 ^ 22 - 0x1600 * n → CanFire n t →
    (0x1B000 : Int) ≤ sy t + vcap * n := by
  induction n with
  | zero => intro t _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro t he hv h1 h2 hc
    obtain ⟨x, hx⟩ := hc
    obtain ⟨a1, a2, a3, a4⟩ := y_step x t hv (by omega) (by omega)
    unfold vcap at *
    rcases hx with hx | ⟨hx0, hx⟩
    · obtain ⟨-, -, e3, e4⟩ := event_pos x t he hx
      have : (0x1B000 : Int) ≤ sy (tFall (midOf x t)) := by
        unfold sy Y24
        rw [e3]
        have := UInt8.le_iff_toNat_le.mp e4
        have := (tFall (midOf x t)).s.y.toNat_lt; have := (tFall (midOf x t)).s.ysub.toNat_lt
        simp only [show (1 : UInt8).toNat = 1 from rfl, show (176 : UInt8).toNat = 176 from rfl] at *
        split <;> omega
      omega
    · have := ih _ hx0 a1 (by omega) (by omega) hx
      unfold vcap at this
      omega

end Smb.Goal.BonusDP

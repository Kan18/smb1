import Smb.Level.Play.LaunchStep
import Smb.Level.Stride
import Smb.Level.Fall

/-!
# Every jump of the launch, frame by frame

In the first frames of play Mario jumps from the ground at height `$B0`, where the fraction of his height is set to 0. So
his height and his vertical speed in frame `n` of the jump are among a few hundred values: they depend on the kind of the
jump and on the frame in which the pad is let go. `flights a` lists them for the frames of certain air `a` (`Smb.Exec.Launch`);
the check goes through them: he is in the air for at least 21 frames, stays on the screen, and comes down at most 4 pixels
into the ground.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Sim Smb.Level.Fall
open Smb.Bound.Opening33 (source raw)
open Smb.Bound.SpeedPlay (mvConc grav_frame fric_frame)

/-- Height and speed with their fractions, the gravity, and the gravity of a fall. -/
structure AirS where
  p : UInt16
  w : UInt16
  g : UInt8
  d : UInt8
  deriving DecidableEq, Hashable, Repr, Inhabited

def cat (a b : UInt8) : UInt16 := (a.toUInt16 <<< 8) ||| b.toUInt16

def airOf (r : Ram) : AirS := ⟨cat (r 0xCE) (r 0x416), cat (r 0x9F) (r 0x433), r 0x709, r 0x70A⟩

/-- One frame in the air. -/
def airMove (s : AirS) (fall : Bool) : AirS :=
  let g := if fall then s.d else s.g
  ⟨s.p + s.w, Smb.Routine.gravityVel 0 g 0 4 s.w, g, s.d⟩

/-- On the way up the pad says which gravity it is. -/
def airWays (s : AirS) : List AirS := (if s.w < 0x8000 then [true] else [true, false]).map (airMove s)

/-- His height does not leave the page. -/
def airHigh (s : AirS) : Bool := if s.w < 0x8000 then s.p ≤ s.p + s.w else s.p + s.w ≤ s.p

/-- The start of a jump. -/
def airFirst : List AirS := [⟨0xB000, 0xFC00, 0x20, 0x70⟩, ⟨0xB000, 0xFC00, 0x1E, 0x60⟩, ⟨0xB000, 0xFB00, 0x28, 0x90⟩]

def airNexts (l : List AirS) : List AirS := ((l.flatMap airWays).filter fun s => s.p < 0xB000).eraseDups

/-- The frames of a jump, one list for each. -/
def airFrames : Nat → List AirS → List (List AirS)
  | 0, _ => []
  | n + 1, l => l :: airFrames n (airNexts l)

def airTable : Array (List AirS) :=
  let l := airFrames 80 (airFirst.map (airMove · false))
  ([] :: (l.drop 19).flatten.eraseDups :: (l.take 19).reverse).toArray

/-- The states with `a` frames of certain air. -/
def flights (a : Nat) : List AirS := airTable[a]!

def airOk : Bool := (List.range 21).all (fun a => (flights a).all fun s =>
    0x1500 ≤ s.p && s.p < 0xB000 && airHigh s && (airWays s).all fun t =>
      (t.p < 0xB000 && (flights (if a = 1 then 1 else a - 1)).contains t && 2 ≤ a + (if a = 1 then 1 else 0)) ||
        (a == 1 && 0xB000 ≤ t.p && t.p < 0xB500 && t.w < 0x600)) &&
  (flights 0).isEmpty && airFirst.all fun s => airHigh s && (flights 20).contains (airMove s false)

theorem air_ok : airOk = true := by native_decide

theorem airs_step {a : Nat} {s : AirS} (ha : a ≤ 20) (h : s ∈ flights a) :
    1 ≤ a ∧ 0x1500 ≤ s.p ∧ s.p < 0xB000 ∧ airHigh s = true ∧ ∀ t ∈ airWays s,
      (t ∈ flights (if a = 1 then 1 else a - 1)) ∨ (a = 1 ∧ 0xB000 ≤ t.p ∧ t.p < 0xB500 ∧ t.w < 0x600) := by
  have k := air_ok
  simp only [airOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, List.contains_eq_mem,
    beq_iff_eq] at k
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := k.1.1 a (by omega) s h
  refine ⟨?_, h1, h2, h3, fun t ht => (h4 t ht).imp (·.1.2) fun x => ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩⟩
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · rw [List.isEmpty_iff.1 k.1.2] at h; exact absurd h List.not_mem_nil
  · exact h0

theorem airs_first {s : AirS} (h : s ∈ airFirst) : airHigh s = true ∧ airMove s false ∈ flights 20 := by
  have k := air_ok
  simp only [airOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at k
  exact k.2 s h

/-! ## The routine on these cells -/

theorem cat_inj {a b c d : UInt8} (h : cat a b = cat c d) : a = c ∧ b = d := by
  unfold cat at h; constructor <;> bv_decide

theorem grav_cells (c m v f h g : UInt8) (one : h = 1)
    (hi : (if cat v f < 0x8000 then decide (cat c m ≤ cat c m + cat v f) else decide (cat c m + cat v f ≤ cat c m)) = true) :
    let pos := (((h.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF
    let vel := Smb.Routine.gravityVel 0 g 0 4 ((v.toUInt16 <<< 8) ||| f.toUInt16)
    cat (pos >>> 8).toUInt8 pos.toUInt8 = cat c m + cat v f ∧ (pos >>> 16).toUInt8 = 1 ∧
      cat (vel >>> 8).toUInt8 vel.toUInt8 = Smb.Routine.gravityVel 0 g 0 4 (cat v f) := by
  subst one
  simp only [cat, Smb.Routine.sext16, Smb.Routine.gravityVel] at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- What `gravApply` does. -/
theorem grav_air {r : Ram} (one : r 0xB5 = 1) (hi : airHigh (airOf r) = true) :
    airOf (gravApply r) = ⟨(airOf r).p + (airOf r).w, Smb.Routine.gravityVel 0 (r 0x709) 0 4 (airOf r).w, r 0x709, r 0x70A⟩ ∧ gravApply r 0xB5 = 1 := by
  have k := grav_cells (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) (r 0xB5) (r 0x709) one hi
  obtain ⟨k1, k2, k3⟩ := k
  have e9 : gravApply r 0x709 = r 0x709 := grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have eA : gravApply r 0x70A = r 0x70A := grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, k2⟩
  unfold airOf
  rw [e9, eA]
  exact (AirS.mk.injEq ..).mpr ⟨k1, k3, rfl, rfl⟩

/-- `LRAir` and the movement: only the gravity moves him up and down. -/
theorem air_air {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (hi : airHigh (airOf r) = true) :
    airOf (airApply r) = ⟨(airOf r).p + (airOf r).w, Smb.Routine.gravityVel 0 (r 0x709) 0 4 (airOf r).w, r 0x709, r 0x70A⟩ ∧
      airApply r 0xB5 = 1 ∧ airApply r 0x1D = r 0x1D := by
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  have k (i : UInt16) (h : i ∉ ([0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF] : List UInt16)) : r2 i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [r2]
    rw [Ram.set_ne _ _ h.2.2.2.2.2.2, mphApply_frame _ _ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1]
    simp only [r1]; split
    · rfl
    · exact fric_frame _ _ _ h.1 h.2.1 h.2.2.1
  have e : airApply r = gravApply r2 := by
    show gravApply (if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2) = _
    rw [ite_eq_right n]
  have o : airOf r2 = airOf r := by
    unfold airOf
    rw [k 0xCE (by decide), k 0x416 (by decide), k 0x9F (by decide), k 0x433 (by decide), k 0x709 (by decide), k 0x70A (by decide)]
  have g := grav_air (r := r2) ((k _ (by decide)).trans one) (by rw [o]; exact hi)
  rw [o, k 0x709 (by decide), k 0x70A (by decide)] at g
  rw [e]
  refine ⟨g.1, g.2, ?_⟩
  rw [grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k _ (by decide)

/-- A frame of the jump. -/
theorem swim_air {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (hi : airHigh (airOf r) = true) :
    airOf (jumpSwimApply r) = airMove (airOf r) (airFall r) ∧ jumpSwimApply r 0xB5 = 1 ∧ jumpSwimApply r 0x1D = r 0x1D := by
  unfold jumpSwimApply jsPreApply
  cases h : airFall r
  · simp only [Bool.false_eq_true, ite_false]
    have := air_air n one hi
    exact ⟨this.1, this.2⟩
  · simp only [ite_true]
    have s (i : UInt16) (h : i ≠ 0x709) : Ram.set r 0x709 (r 0x70A) i = r i := Ram.set_ne _ _ h
    have e : airOf (Ram.set r 0x709 (r 0x70A)) = { airOf r with g := r 0x70A } := by
      unfold airOf
      rw [s 0xCE (by decide), s 0x416 (by decide), s 0x9F (by decide), s 0x433 (by decide), s 0x70A (by decide), Ram.set_same]
    have := air_air (r := Ram.set r 0x709 (r 0x70A)) (by rw [s _ (by decide)]; exact n) (by rw [s _ (by decide)]; exact one) (by rw [e]; exact hi)
    rw [e, s 0x1D (by decide), s 0x70A (by decide), Ram.set_same] at this
    exact ⟨this.1, this.2⟩

theorem airFall_down {r : Ram} (h : (airOf r).w < 0x8000) : airFall r = true := by
  have : r 0x9F < 0x80 := by
    simp only [airOf, cat] at h
    generalize r 0x9F = a at *; generalize r 0x433 = b at *
    bv_decide
  unfold airFall; rw [decide_eq_true this, Bool.true_or]

theorem swim_ways {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (hi : airHigh (airOf r) = true) :
    airOf (jumpSwimApply r) ∈ airWays (airOf r) := by
  rw [(swim_air n one hi).1]
  refine List.mem_map.2 ⟨_, ?_, rfl⟩
  split
  · rename_i h; rw [airFall_down h]; exact List.mem_cons_self
  · cases airFall r <;> simp

/-- Up and down, `moveRam` is the moves themselves. -/
theorem move_up (r : Ram) (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) :
    moveRam r i = raw (source r) i := by
  rw [Stride.moveRam_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  unfold scrollApply
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

theorem airOf_congr {r r' : Ram} (h : ∀ i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A] : List UInt16), r' i = r i) : airOf r' = airOf r := by
  unfold airOf
  rw [h 0xCE (by decide), h 0x416 (by decide), h 0x9F (by decide), h 0x433 (by decide), h 0x709 (by decide), h 0x70A (by decide)]

/-- How high he is at the end of a frame of the launch, `a` frames of air being certain. -/
structure Up (a : Nat) (r : Ram) : Prop where
  page : r 0xB5 = 1
  spot : (a = 0 ∧ r 0x1D = 0 ∧ r 0xCE = 0xB0 ∧ r 0x9F = 0 ∧ r 0x433 = 0) ∨ (1 ≤ a ∧ a ≤ 20 ∧ r 0x1D = 1 ∧ airOf r ∈ flights a)

/-- Where the routine takes him: he stays on the ground; he is in the air; or he comes down into the ground, but only when the
jump may be over. -/
def Rise (a : Nat) (st : UInt8) (b : Ram) : Prop :=
  (a = 0 ∧ st = 0 ∧ b 0x1D = 0 ∧ b 0xCE = 0xB0 ∧ b 0x9F = 0 ∧ b 0x433 = 0) ∨
  (∃ a', airNext a st a' ∧ 1 ≤ a' ∧ a' ≤ 20 ∧ b 0x1D = 1 ∧ airOf b ∈ flights a') ∨
  (a = 1 ∧ st ≠ 0 ∧ b 0x1D = 1 ∧ 0xB0 ≤ b 0xCE ∧ b 0xCE < 0xB5 ∧ b 0x9F < 6)

theorem jump_first (x : UInt8) (c : UInt8) (hc : c = 0xB0) :
    (⟨cat c 0, cat (tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 x)) (tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 x)),
      tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 x), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 x)⟩ : AirS) ∈ airFirst := by
  subst hc
  have : ∀ n : Nat, n < 256 → (⟨cat 0xB0 0, cat (tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 n.toUInt8)) (tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 n.toUInt8)),
      tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 n.toUInt8), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 n.toUInt8)⟩ : AirS) ∈ airFirst := by
    native_decide
  have h := this x.toNat x.toNat_lt
  rwa [show x.toNat.toUInt8 = x from UInt8.ofNat_toNat] at h

theorem jump_set (q : Smb.Model.Play.Ram) (h : (jumpInOf q).starts = true) : jumpApply q = (((((((((((q.set 0x782 0x20).set 0x416 0).set 0x433 (jumpStart (jumpInOf q)).ymf).set 0x707 (q 0xB5)).set 0x708 (q 0xCE)).set 0x1D 1)
          ).set 0x706 1).set 0x709 (jumpStart (jumpInOf q)).vf).set 0x70A (jumpStart (jumpInOf q)).vfd).set 0x9F (jumpStart (jumpInOf q)).ySpeed).set 0xFF (jumpStart (jumpInOf q)).sound := by
  unfold jumpApply; rw [h]; rfl

/-- **His height behind the routine.** -/
theorem up_move {a : Nat} {r : Ram} (d : Dry r) (h8 : r 0x0E = 8) (u : Up a r) :
    moveRam r 0xB5 = 1 ∧ Rise a (source r 0x1D) (moveRam r) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  have M (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) := move_up r i h
  -- what the moves start from
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x0E, 0x708, 0x706] : List UInt16)) : s i = source r i := by
    refine (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by
    rw [hs _ (by decide)]
    show jumpApply q 0x0E ≠ 0x0B
    rw [jump_frame _ _ (by decide), hq _ (by decide), h8]; decide
  have raw0 (h : source r 0x1D = 0) : raw (source r) = onGroundApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), ite_eq_left h]
  have raw1 (h : source r 0x1D = 1) : raw (source r) = jumpSwimApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), h]; rfl
  have os : airOf s = airOf (source r) := airOf_congr fun i hi => hs i (by revert i; decide)
  have oq : airOf q = airOf r := airOf_congr fun i hi => hq i (by revert i; decide)
  have oM : airOf (moveRam r) = airOf (raw (source r)) := airOf_congr fun i hi => M i (by revert i; decide)
  have go (h1 : source r 0x1D = 1) (h5 : source r 0xB5 = 1) (hi : airHigh (airOf (source r)) = true) :
      moveRam r 0xB5 = 1 ∧ moveRam r 0x1D = 1 ∧ airOf (moveRam r) ∈ airWays (airOf (source r)) ∧
        airOf (moveRam r) = airMove (airOf (source r)) (airFall s) := by
    have a1 : s 0xB5 = 1 := (hs _ (by decide)).trans h5
    have a2 : airHigh (airOf s) = true := by rw [os]; exact hi
    have k := swim_air hE a1 a2
    have w := swim_ways hE a1 a2
    rw [os] at k w
    rw [oM, M _ (by decide), M _ (by decide), raw1 h1]
    exact ⟨k.2.1, k.2.2.trans ((hs _ (by decide)).trans h1), w, k.1⟩
  have stay (h : (jumpInOf q).starts = false) : source r = q := by
    show jumpApply q = q
    unfold jumpApply; rw [h]; rfl
  rcases u.spot with ⟨a0, g1, g2, g3, g4⟩ | ⟨h1, h2, g1, g2⟩
  · cases hj : (jumpInOf q).starts
    · -- he stays on the ground
      have e := stay hj
      have s0 : source r 0x1D = 0 := by rw [e, hq _ (by decide)]; exact g1
      have g (i : UInt16) (h : i ∈ ([0xCE, 0x9F, 0x433, 0x1D, 0xB5] : List UInt16)) : moveRam r i = r i := by
        rw [M i (by revert i; decide), raw0 s0, onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), e, hq i (by revert i; decide)]
      exact ⟨(g _ (by decide)).trans u.page, .inl ⟨a0, s0, (g _ (by decide)).trans g1, (g _ (by decide)).trans g2, (g _ (by decide)).trans g3, (g _ (by decide)).trans g4⟩⟩
    · -- a jump
      have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
          tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
          tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
        unfold jumpStart
        simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
      have src := jump_set q hj
      change source r = _ at src
      have s1 : source r 0x1D = 1 := by rw [src]; rfl
      have s5 : source r 0xB5 = 1 := by rw [src]; exact (hq 0xB5 (by decide)).trans u.page
      have sC : source r 0xCE = 0xB0 := by rw [src]; exact (hq 0xCE (by decide)).trans g2
      have s8 : source r 0x708 = 0xB0 := by rw [src]; exact (hq 0xCE (by decide)).trans g2
      have s6 : source r 0x706 = 1 := by rw [src]; rfl
      have m : airOf (source r) ∈ airFirst := by
        have k := jump_first (q 0x700) (source r 0xCE) sC
        have e : airOf (source r) = ⟨cat (source r 0xCE) 0, cat (jumpStart (jumpInOf q)).ySpeed (jumpStart (jumpInOf q)).ymf,
            (jumpStart (jumpInOf q)).vf, (jumpStart (jumpInOf q)).vfd⟩ := by rw [src]; rfl
        rw [e, eo]; exact k
      have f := airs_first m
      have k := go s1 s5 f.1
      have nf : airFall s = false := by
        have h9 : ¬ (airOf (source r)).w < 0x8000 := by
          revert m; generalize airOf (source r) = z; intro m
          simp only [airFirst, List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl | rfl <;> decide
        have h9 : ¬ source r 0x9F < 0x80 := fun h => h9 (by
          simp only [airOf, cat]
          generalize source r 0x9F = a at *; generalize source r 0x433 = b at *
          bv_decide)
        unfold airFall
        rw [hs 0x9F (by decide), hs 0x708 (by decide), hs 0xCE (by decide), hs 0x706 (by decide), sC, s8, s6, decide_eq_false h9]
        simp
      rw [nf] at k
      refine ⟨k.1, .inr (.inl ⟨20, ?_, by decide, by decide, k.2.1, by rw [k.2.2.2]; exact f.2⟩)⟩
      unfold airNext
      rw [ite_eq_left a0, ite_eq_right (by rw [s1]; decide)]
  · -- in the air
    have ns : (jumpInOf q).starts = false := by
      unfold JumpIn.starts jumpInOf
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim, g1]
      simp
    have e := stay ns
    obtain ⟨_, p1, p2, p3, p4⟩ := airs_step h2 g2
    have s1 : source r 0x1D = 1 := by rw [e, hq _ (by decide)]; exact g1
    have k := go s1 (by rw [e, hq _ (by decide)]; exact u.page) (by rw [e, oq]; exact p3)
    rw [e, oq] at k
    refine ⟨k.1, ?_⟩
    have a0 : a ≠ 0 := by omega
    rcases p4 _ k.2.2.1 with m | ⟨m1, m2, m3, m4⟩
    · refine .inr (.inl ⟨_, ?_, ?_, ?_, k.2.1, m⟩)
      · unfold airNext Smb.Exec.Launch.airAfter; rw [ite_eq_right a0]; split <;> simp
      · split <;> omega
      · split <;> omega
    · refine .inr (.inr ⟨m1, by rw [s1]; decide, k.2.1, ?_, ?_, ?_⟩)
      all_goals
        simp only [airOf, cat] at m2 m3 m4
        generalize moveRam r 0xCE = c at *; generalize moveRam r 0x416 = m at *
        generalize moveRam r 0x9F = v at *; generalize moveRam r 0x433 = f at *
        bv_decide

#print axioms up_move
end Smb.Level.Play

import Smb.Level.Surface.PoleMove
import Smb.Level.Surface.PoleSoonHold

/-!
# A real frame is a step of the paths by the pole

`presses_move`: `treads_move` with `$490`, and with nothing asked of his height but that the movement leaves him on the screen (`$B5` = 1 behind it). `Frame r r'`: one run
that is not paused, from his routine (`$B0E9`) in `r` to his routine in the next such run, in `r'`; `Frame.goes` makes it a step of `Goes`. `ram_hold_9` is `hold_9` for a
sequence of these.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Exec.PoleBase (sv)
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (mvC scC mvConc fric_frame)
open Smb.Bound.Opening33 (X stepX stopped readX source raw)
open Smb.Exec.Launch (lrOf)

/-! ## On the screen before and behind the movement, his height did not leave the page -/

theorem grav_page (c m v f h : UInt8) (one : h = 1)
    (up : ((((h.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF) >>> 16 = 1) :
    (if cat v f < 0x8000 then decide (cat c m ≤ cat c m + cat v f) else decide (cat c m + cat v f ≤ cat c m)) = true := by
  subst one
  simp only [cat, Smb.Routine.sext16] at *
  bv_decide

theorem byte_one (p : UInt32) (h : ((p &&& 0xFFFFFF) >>> 16).toUInt8 = 1) : (p &&& 0xFFFFFF) >>> 16 = 1 := by bv_decide

theorem grav_high {r : Ram} (one : r 0xB5 = 1) (up : gravApply r 0xB5 = 1) : airHigh (airOf r) = true :=
  grav_page (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) (r 0xB5) one (byte_one _ up)

theorem air_high {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (up : airApply r 0xB5 = 1) : airHigh (airOf r) = true := by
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
  have o : airOf r2 = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  rw [← o]
  exact grav_high ((k _ (by decide)).trans one) (by rw [← e]; exact up)

/-- `airHigh` does not see the gravities. -/
theorem high_same {a b : AirS} (p : a.p = b.p) (w : a.w = b.w) : airHigh a = airHigh b := by unfold airHigh; rw [p, w]

theorem set_high {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (up : airApply (Ram.set r 0x709 (r 0x70A)) 0xB5 = 1) : airHigh (airOf r) = true := by
  have s (i : UInt16) (h : i ≠ 0x709) : Ram.set r 0x709 (r 0x70A) i = r i := Ram.set_ne _ _ h
  have := air_high (r := Ram.set r 0x709 (r 0x70A)) (by rw [s _ (by decide)]; exact n) (by rw [s _ (by decide)]; exact one) up
  rw [← this]
  exact high_same (by unfold airOf; rw [s 0xCE (by decide), s 0x416 (by decide)]) (by unfold airOf; rw [s 0x9F (by decide), s 0x433 (by decide)])

theorem swim_high {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (up : jumpSwimApply r 0xB5 = 1) : airHigh (airOf r) = true := by
  unfold jumpSwimApply jsPreApply at up
  split at up
  · exact set_high n one up
  · exact air_high n one up

/-- What starts a jump: the height keeps its page. -/
theorem jump_page (h w : UInt16) (row : h &&& 0xF00 = 0) (low : h < 0x500) (c : w = 0xFC00 ∨ w = 0xFB00) : ¬ (h &&& 0xFF00) + w ≤ h &&& 0xFF00 := by bv_decide

theorem not_low {w : UInt16} (c : w = 0xFC00 ∨ w = 0xFB00) : ¬ w < 0x8000 := by rcases c with rfl | rfl <;> decide

theorem leap_low {h : UInt16} (row : h &&& 0xF00 = 0) (low : h < 0x500) (xa : UInt8) : airHigh (leap h xa) = false := by
  have c := (leap_nat xa.toNat xa.toNat_lt).2
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at c
  have w : (leap h xa).w = (leap 0xB000 xa).w := rfl
  unfold airHigh
  rw [w, ite_eq_right (not_low c)]
  exact decide_eq_false (jump_page h _ row low c)

/-- **His height behind the routine**, as `air_move`, if he is on the screen behind it. -/
theorem air_moves {r : Ram} (d : Dry r) (h8 : r 0x0E = 8) (one : r 0xB5 = 1) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (row : r 0x1D = 0 → (airOf r).p &&& 0xF00 = 0) (up : moveRam r 0xB5 = 1) :
    (source r 0x1D = 0 ∧ r 0x1D = 0 ∧ airOf (moveRam r) = airOf r) ∨
      (source r 0x1D = 1 ∧ r 0x1D = 0 ∧ 0x500 ≤ (airOf r).p ∧ airOf (moveRam r) = airMove (leap (airOf r).p (r 0x700)) false) ∨
      (source r 0x1D = r 0x1D ∧ r 0x1D ≠ 0 ∧ airHigh (airOf r) = true ∧ airOf (moveRam r) ∈ airWays (airOf r)) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x0E, 0x708, 0x706] : List UInt16)) : s i = source r i := by
    refine (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by
    rw [hs _ (by decide)]
    show jumpApply q 0x0E ≠ 0x0B
    rw [jump_frame _ _ (by decide), hq _ (by decide), h8]; decide
  have os : airOf s = airOf (source r) := airOf_congr fun i hi => hs i (by revert i; decide)
  have M (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) := move_up r i h
  -- in the air the movement says so
  have high (h : source r 0x1D = 1 ∨ source r 0x1D = 2) (one' : source r 0xB5 = 1) : airHigh (airOf (source r)) = true := by
    rw [← os]
    have u : raw (source r) 0xB5 = 1 := (M _ (by decide)).symm.trans up
    change mvConc (xPhysApply (source r)) 0xB5 = 1 at u
    unfold mvConc at u
    rw [phys_frame _ _ (by decide)] at u
    rcases h with h | h <;> rw [h] at u
    · exact swim_high hE ((hs _ (by decide)).trans one') u
    · exact set_high hE ((hs _ (by decide)).trans one') u
  have stay (h : (jumpInOf q).starts = false) : source r = q := by
    show jumpApply q = q
    unfold jumpApply; rw [h]; rfl
  have oq : airOf q = airOf r := airOf_congr fun i hi => hq i (by revert i; decide)
  by_cases r0 : r 0x1D = 0
  · cases hj : (jumpInOf q).starts
    · have e := stay hj
      have s0 : source r 0x1D = 0 := by rw [e, hq _ (by decide)]; exact r0
      refine .inl ⟨s0, r0, airOf_congr fun i hi => ?_⟩
      have raw0 : raw (source r) = onGroundApply s := by
        show mvConc (xPhysApply (source r)) = _
        unfold mvConc
        rw [phys_frame _ _ (by decide), ite_eq_left s0]
      rw [M i (by revert i; decide), raw0, onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), e, hq i (by revert i; decide)]
    · have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
          tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
          tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
        unfold jumpStart
        simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
      have src := jump_set q hj
      change source r = _ at src
      have s1 : source r 0x1D = 1 := by rw [src]; rfl
      have s5 : source r 0xB5 = 1 := by rw [src]; exact (hq 0xB5 (by decide)).trans one
      have m : airOf (source r) = leap (airOf r).p (r 0x700) := by
        have e : airOf (source r) = ⟨cat (q 0xCE) 0, cat (jumpStart (jumpInOf q)).ySpeed (jumpStart (jumpInOf q)).ymf,
            (jumpStart (jumpInOf q)).vf, (jumpStart (jumpInOf q)).vfd⟩ := by rw [src]; rfl
        rw [e, eo, hq 0xCE (by decide), hq 0x700 (by decide)]
        have : cat (r 0xCE) 0 = (airOf r).p &&& 0xFF00 := by
          simp only [airOf, cat]
          generalize r 0xCE = a; generalize r 0x416 = b
          bv_decide
        rw [this]; rfl
      have hi := high (.inl s1) s5
      rw [m] at hi
      have page : 0x500 ≤ (airOf r).p := by
        rcases u16_split (airOf r).p 0x500 with k | k
        · rw [leap_low (row r0) k] at hi; cases hi
        · exact k
      rcases (air_move d h8 one st (fun h => absurd r0 h) fun _ => page).2.2 with ⟨a, _⟩ | ⟨a, _, z⟩ | ⟨_, b, _⟩
      · rw [s1] at a; cases a
      · exact .inr (.inl ⟨a, r0, page, z⟩)
      · exact absurd r0 b
  · have ns : (jumpInOf q).starts = false := by
      unfold JumpIn.starts jumpInOf
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim]
      rcases st with h | h | h
      · exact absurd h r0
      · rw [h]; simp
      · rw [h]; simp
    have e := stay ns
    have sr : source r 0x1D = r 0x1D := by rw [e]; exact hq _ (by decide)
    have hi := high (by rw [sr]; exact st.resolve_left r0) (by rw [e, hq _ (by decide)]; exact one)
    rw [e, oq] at hi
    rcases (air_move d h8 one st (fun _ => hi) fun h => absurd h r0).2.2 with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨a, b, z⟩
    · exact absurd b r0
    · exact absurd b r0
    · exact .inr (.inr ⟨a, b, hi, z⟩)

/-! ## The movement -/

/-- What is asked of the state at his routine (`$B0E9`) in a frame by the pole. All but `inside` and `one` is in the area's condition and `Hale`: `Moves.of`. -/
structure Moves (r : Ram) : Prop where
  dry : Dry r
  engine : r 0x0E = 8
  /-- He is on the screen. Above it (`$B5` = 0) is left out. -/
  one : r 0xB5 = 1
  land : r 0x74E ≠ 0
  falls : Fall.Falls r
  row : r 0x1D = 0 → (airOf r).p &&& 0xF00 = 0
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  /-- He is not at the edges of the screen. -/
  inside : Inside r

theorem slow_7000 (v f d : UInt8) (h : vOk v f d = true) (dn : cat v f < 0x8000) : cat v f < 0x7000 := by
  unfold vOk at h; unfold cat at *; bv_decide

/-- **The movement of a real frame is a step `Presses`**, if he is on the screen behind it. -/
theorem presses_move {r : Ram} (M : Moves r) (up : moveRam r 0xB5 = 1) :
    ∃ y : X, readX (moveRam r) = stopped y y.v ∧ Presses (footOf r) (r 0x490) y (placeR (moveRam r)) (airOf (moveRam r)) := by
  obtain ⟨v, pl, _⟩ := place_move M.dry.spring M.speed M.edge M.world M.inside
  obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, _⟩ := source_cells r M.engine
  have step := Smb.Bound.Opening33.read_raw (source r)
  rw [Stride.source_x, c74E, c0E, M.engine, c490] at step
  refine ⟨readX (raw (source r)), by rw [x_move, v]; rfl, ?_⟩
  have sp : speed r = (readX (raw (source r))).v := rfl
  rw [pl, sp]
  rcases air_moves M.dry M.engine M.one M.falls.state M.row up with ⟨a, b, z⟩ | ⟨a, b, p, z⟩ | ⟨a, b, hi, z⟩
  · rw [z]
    refine .ground (sb := source r 0x6FC) (timer := source r 0x783) M.land b ?_
    rw [step, a, (cg a).2, c0A]; rfl
  · rw [z]
    exact .jump M.land c0C b (by rw [a]; decide) p step
  · exact .flight M.land c0C b (by rw [a]; exact b) hi (slow_7000 _ _ _ M.falls.speed) step z

/-! ## The frame -/

/-- What a path sees of a RAM. -/
def spotOf (r : Ram) : Spot := ⟨footOf r, r 0x490⟩

def pathCells : List UInt16 := [0x57, 0x705, 0x33, 0x45, 0x700, 0x703, 0x6D, 0x86, 0x400, 0x1D, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x490]

theorem spot_congr {r r' : Ram} (h : ∀ i ∈ pathCells, r' i = r i) : spotOf r' = spotOf r := by
  have k (i : UInt16) (m : i ∈ pathCells) := h i m
  unfold spotOf footOf readX placeR airOf
  rw [k 0x57 (by decide), k 0x705 (by decide), k 0x33 (by decide), k 0x45 (by decide), k 0x700 (by decide), k 0x703 (by decide), k 0x6D (by decide),
    k 0x86 (by decide), k 0x400 (by decide), k 0x1D (by decide), k 0xCE (by decide), k 0x416 (by decide), k 0x9F (by decide), k 0x433 (by decide),
    k 0x709 (by decide), k 0x70A (by decide), k 0x490 (by decide)]

theorem path_mcell : ∀ i ∈ pathCells, Mcell i = true := by decide

/-- The same for the RAM `q` at `$B15A`, which is `moveRam r` on the model's cells (`the_move`). -/
theorem presses_at {r q : Ram} (M : Moves r) (a : AgreeM q (moveRam r)) (up : q 0xB5 = 1) :
    ∃ y : X, readX q = stopped y y.v ∧ Presses (footOf r) (r 0x490) y (placeR q) (airOf q) := by
  have e : footOf q = footOf (moveRam r) := congrArg Spot.foot (spot_congr fun i hi => a i (path_mcell i hi))
  have e1 : readX q = readX (moveRam r) := congrArg Foot.x e
  have e2 : placeR q = placeR (moveRam r) := congrArg Foot.p e
  have e3 : airOf q = airOf (moveRam r) := congrArg Foot.air e
  rw [e1, e2, e3]
  exact presses_move M ((a 0xB5 (by decide)).symm.trans up)

/-- Pixels 3136 to 3199: the four columns of the map around the pole. -/
def NearPole (q : Ram) : Prop := 3136 * 256 ≤ placeR q ∧ placeR q < 3187 * 256

/-- **One run that is not paused**, from his routine in `r` over the collision in `q` (`$B15A`) to his routine in the next such run, in `r'`. -/
structure Frame (r q r' : Ram) : Prop where
  moves : Moves r
  /-- `the_move`. -/
  move : AgreeM q (moveRam r)
  /-- The map and his cells, by the pole. `Site` has that he is on the screen behind the movement. -/
  site : NearPole q → Site q
  /-- `collision_run`, and nothing behind it touches his cells: no enemy is near. -/
  back : NearPole q → ∀ i ∈ pathCells, r' i = collided q i
  /-- With the push of a wall he does not gain more than 40/16 pixels (`Paced.succ`), and the push itself is a pixel. -/
  gain : placeR r' ≤ placeR r + 640
  push : placeR r' ≤ placeR q + 256

variable {r q r' : Ram}

/-- **A frame by the pole is a step of `Goes`.** -/
theorem Frame.goes (f : Frame r q r') (inv : Round.Inv (footOf r) ∧ Level (footOf r)) (n : NearPole q) : Goes (spotOf r) (spotOf r') := by
  have t := f.site n
  obtain ⟨y, hx, mv⟩ := presses_at f.moves f.move t.screen
  have g := Soon.goes (s := spotOf r) inv t hx mv
  rwa [show (⟨footOf (collided q), collided q 0x490⟩ : Spot) = spotOf (collided q) from rfl, ← spot_congr (f.back n)] at g

theorem place_step (M : Moves r) (a : AgreeM q (moveRam r)) : placeR q ≤ placeR r + 640 := by
  have e : placeR q = placeR (moveRam r) := congrArg (Foot.p ∘ Spot.foot) (spot_congr fun i hi => a i (path_mcell i hi))
  rw [e, (place_move M.dry.spring M.speed M.edge M.world M.inside).2.1]
  have := (sv_16 _ (speed_ok (r := r) M.speed)).2.1.2
  omega

/-! ## The grab -/

/-- He does not come deeper than 4 pixels into the floor, and is not on the way up in it. On a path by the pole this is proved (`Site.near`). -/
def Soft (q : Ram) : Prop := q 0xCE ≤ 0xB4 ∧ (0xB0 ≤ q 0xCE → q 0x9F < 0x80)

theorem hold_px (t : Site q) (s : Soft q) (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : 3158 * 256 ≤ placeR q := by
  rcases u8_split (q 0xCE) 0xA0 with k | k
  · have a : Above q := ⟨t.high, t.page, t.x1, t.x3, k, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
    exact (u8_absurd (by have := a.beside.y; bv_decide : sideInput q 0xCE < 0xA2) low).elim
  · have a : Ready q := ⟨t.low, t.page, t.x1, t.x2, k, s.1, s.2, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
    have := reach_px (h.reach (.inl a)).2
    omega

variable {w p : Nat → Ram} {n : Nat}

/-- `Frame`s by the pole are a path. -/
theorem frames_path (start : Round.Inv (footOf (w 0)) ∧ Level (footOf (w 0))) (path : ∀ i, i < n → Frame (w i) (p i) (w (i + 1)) ∧ NearPole (p i)) :
    ∀ i, i < n → Goes (spotOf (w i)) (spotOf (w (i + 1))) := by
  have all : ∀ k, k ≤ n → ∀ i, i < k → Goes (spotOf (w i)) (spotOf (w (i + 1))) := by
    intro k
    induction k with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact ih (by omega) i h
      · have inv := inv_path (w := fun i => spotOf (w i)) start (ih (by omega))
        exact (path i (by omega)).1.goes inv (path i (by omega)).2
  exact all n (Nat.le_refl n)

/-- **`hold_9` for the ROM's frames.** `w i` is the state at his routine in the run `i + 1`, `p i` the state at its collision. From below pixel 3153 he takes hold of the
pole at `$A2` or lower on the screen in the ninth run at the earliest. -/
theorem ram_hold_9 (start : From (footOf (w 0))) (place : placeR (w 0) < 807168) (path : ∀ i, i < n → Frame (w i) (p i) (w (i + 1)))
    (M : Moves (w n)) (a : AgreeM q (moveRam (w n))) (t : Site q) (soft : (∃ i, i < n ∧ ¬ NearPole (p i)) → Soft q)
    (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : 8 ≤ n := by
  by_cases all : ∀ i, i < n → NearPole (p i)
  · obtain ⟨y, _, mv⟩ := presses_at M a t.screen
    exact hold_9 (w := fun i => spotOf (w i)) start place (frames_path start.inv fun i hi => ⟨path i hi, all i hi⟩) t mv h low
  -- he was left of pixel 3136: then he is too far away
  · obtain ⟨j, hj, far⟩ : ∃ i, i < n ∧ ¬ NearPole (p i) := by
      simpa only [Classical.not_forall, not_imp, exists_prop] using all
    refine Nat.le_of_not_lt fun small => ?_
    have run (i k : Nat) (hk : i + k ≤ n) : placeR (w (i + k)) ≤ placeR (w i) + 640 * k := by
      induction k with
      | zero => simp
      | succ k ih => have := ih (by omega); have := (path (i + k) (by omega)).gain; rw [← Nat.add_assoc]; push_cast; omega
    have e0 := run 0 j (by omega)
    rw [Nat.zero_add] at e0
    have e1 := place_step (path j hj).moves (path j hj).move
    have e2 := (path j hj).push
    have e3 := run (j + 1) (n - (j + 1)) (by omega)
    rw [show j + 1 + (n - (j + 1)) = n by omega] at e3
    have e4 := place_step M a
    have e5 := hold_px t (soft ⟨j, hj, far⟩) h low
    unfold NearPole at far
    omega

/-- **From below pixel 3138 distance alone gives it**, and nothing is asked of the state at the start. -/
theorem ram_hold_far (place : placeR (w 0) < 803328) (path : ∀ i, i < n → Frame (w i) (p i) (w (i + 1)))
    (M : Moves (w n)) (a : AgreeM q (moveRam (w n))) (t : Site q) (soft : Soft q) (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : 8 ≤ n := by
  have run : ∀ k, k ≤ n → placeR (w k) ≤ placeR (w 0) + 640 * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; have := ih (by omega); have := (path k (by omega)).gain; push_cast; omega
  have e3 := run n (Nat.le_refl n)
  have e4 := place_step M a
  have e5 := hold_px t soft h low
  omega

#print axioms presses_move
#print axioms ram_hold_9
end Smb.Level.Surface.Soon

import Smb.Level.Surface.FlatSoar

/-!
# Up and down does not depend on where he is on the screen

`Off r r'`: the two agree but for his place and the screen's edges (`across`). `Off.vert`: then his routine leaves the same height, state and speed up and down (`vert`).

So what is known of his height for a Mario between the screen's edges (`Moves`, with `Inside`) holds for anyone: `mid r` is `r` with him at pixel 3009, 100 pixels from the edge.
`Strolls`: `Moves` without the screen. `Strolls.grounded` and `Strolls.lifted`: his footing and how he may rise, from `Strike.grounded` and `Rides.lifted` for `mid`.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Stride
open Smb.Level.Surface.Falling (Airy Lower Unsped Strike)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay (mvConc fric_frame grav_frame)
open Smb.Bound.Opening33 (source raw)

/-- His place, the screen's edges, and a platform's push. -/
def across : List UInt16 := [0x6D, 0x86, 0x400, 0x71A, 0x71B, 0x71C, 0x71D, 0x3A1]
def vert : List UInt16 := [0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5]

/-- The same but for `across`. -/
def Off (r r' : Ram) : Prop := ∀ i, i ∉ across → r' i = r i

variable {r r' q e s : Ram}

theorem Off.set (h : Off r r') (a : UInt16) (v : UInt8) : Off (Ram.set r a v) (Ram.set r' a v) := fun i hi => by
  unfold Ram.set; split
  · rfl
  · exact h i hi

theorem Off.ctrl (h : Off r r') : Off (ctrlInApply r) (ctrlInApply r') := fun i hi => by
  have j : ctrlInJoy r' = ctrlInJoy r := by unfold ctrlInJoy ctrlInClear; rw [h 0x74E (by decide), h 0xB5 (by decide), h 0xCE (by decide), h 0x6FC (by decide)]
  have d : ctrlInDown r' = ctrlInDown r := by unfold ctrlInDown; rw [j, h 0x1D (by decide)]
  unfold ctrlInApply
  rw [j, d, h 0x0E (by decide), h i hi]

theorem Off.crouch (h : Off r r') : Off (crouchApply r) (crouchApply r') := fun i hi => by
  unfold crouchApply
  rw [h 0x754 (by decide), h 0x1D (by decide), h 0x714 (by decide), h 0x0B (by decide), h i hi]

theorem Off.jump (h : Off r r') : Off (jumpApply r) (jumpApply r') := by
  have j : jumpInOf r' = jumpInOf r := by
    unfold jumpInOf
    rw [h 0x70E (by decide), h 0x0A (by decide), h 0x0D (by decide), h 0x1D (by decide), h 0x704 (by decide), h 0x782 (by decide), h 0x9F (by decide), h 0xB5 (by decide),
      h 0xCE (by decide), h 0x700 (by decide), h 0x47D (by decide), h 0x754 (by decide)]
  unfold jumpApply
  rw [j, h 0xB5 (by decide), h 0xCE (by decide)]
  split
  · exact ((((((((((h.set _ _).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _
  · exact h

theorem Off.phys (h : Off r r') : Off (xPhysApply r) (xPhysApply r') := by
  have j : xPhysInOf r' = xPhysInOf r := by
    unfold xPhysInOf
    rw [h 0x1D (by decide), h 0x700 (by decide), h 0x74E (by decide), h 0x0C (by decide), h 0x45 (by decide), h 0x0A (by decide), h 0x783 (by decide), h 0x703 (by decide),
      h 0x0E (by decide), h 0x33 (by decide)]
  unfold xPhysApply
  rw [j]
  exact (((((h.set _ _).set _ _).set _ _).set _ _).set _ _)

/-- In the air only the gravity moves him up and down. -/
theorem air_grav (n : r 0x0E ≠ 0x0B) (i : UInt16) (hi : i ∈ vert) : airApply r i = gravApply r i := by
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
  rw [e]
  exact grav_vert (fun i hi => k i (by revert i; decide)) i hi
where
  grav_vert {r r' : Ram} (h : ∀ i ∈ vert, r' i = r i) (i : UInt16) (hi : i ∈ vert) : gravApply r' i = gravApply r i := by
    have y : Smb.Routine.ypos24 r' 0 = Smb.Routine.ypos24 r 0 := by
      show (r' 0xB5).toUInt32 <<< 16 ||| (r' 0xCE).toUInt32 <<< 8 ||| (r' 0x416).toUInt32 = _
      rw [h 0xB5 (by decide), h 0xCE (by decide), h 0x416 (by decide)]; rfl
    have v : Smb.Routine.yvel16 r' 0 = Smb.Routine.yvel16 r 0 := by
      show (r' 0x9F).toUInt16 <<< 8 ||| (r' 0x433).toUInt16 = _
      rw [h 0x9F (by decide), h 0x433 (by decide)]; rfl
    unfold gravApply
    rw [y, v, h 0x709 (by decide)]
    simp only [Ram.set, h i hi]

theorem Off.grav (h : Off r r') (i : UInt16) (hi : i ∈ vert) : gravApply r' i = gravApply r i :=
  air_grav.grav_vert (fun i hi => h i (by revert i; decide)) i hi

theorem Off.air (h : Off r r') (n : r 0x0E ≠ 0x0B) (i : UInt16) (hi : i ∈ vert) : airApply r' i = airApply r i := by
  rw [air_grav n i hi, air_grav (by rw [h _ (by decide)]; exact n) i hi]; exact h.grav i hi

/-- **His routine up and down**, from two states that agree but for `across`. -/
theorem Off.vert (h : Off r r') (n : r 0x0E ≠ 0x0B) (i : UInt16) (hi : i ∈ vert) : moveRam r' i = moveRam r i := by
  rw [move_up r' i hi, move_up r i hi]
  have g : Off (Ram.set (xPhysApply (source r)) 0x789 0x18) (Ram.set (xPhysApply (source r')) 0x789 0x18) := h.ctrl.crouch.jump.phys.set _ _
  have st : xPhysApply (source r') 0x1D = xPhysApply (source r) 0x1D := h.ctrl.crouch.jump.phys _ (by decide)
  have n' : Ram.set (xPhysApply (source r)) 0x789 0x18 0x0E ≠ 0x0B := by rw [Ram.set_ne _ _ (by decide), pre_same r _ (by decide)]; exact n
  show mvConc (xPhysApply (source r')) i = mvConc (xPhysApply (source r)) i
  unfold mvConc
  rw [st]
  generalize Ram.set (xPhysApply (source r)) 0x789 0x18 = a at *
  generalize Ram.set (xPhysApply (source r')) 0x789 0x18 = b at *
  split
  · rw [onGroundApply_keep _ _ (by revert i; decide), onGroundApply_keep _ _ (by revert i; decide)]; exact g i (by revert i; decide)
  split
  · have f : airFall b = airFall a := by
      unfold airFall
      rw [g 0x9F (by decide), g 0x0A (by decide), g 0x0D (by decide), g 0x708 (by decide), g 0xCE (by decide), g 0x706 (by decide)]
    unfold jumpSwimApply jsPreApply
    rw [f, g 0x70A (by decide)]
    split
    · exact (g.set _ _).air (by rw [Ram.set_ne _ _ (by decide)]; exact n') i hi
    · exact g.air n' i hi
  · unfold fallingApply
    rw [g 0x70A (by decide)]
    exact (g.set _ _).air (by rw [Ram.set_ne _ _ (by decide)]; exact n') i hi

/-! ## In the middle of the screen -/

/-- **The same Mario at pixel 3009, 100 pixels from the screen's left edge.** -/
def mid (r : Ram) : Ram := fun i =>
  if i = 0x6D then 0x0B else if i = 0x86 then 0xC1 else if i = 0x400 then 0x7F else if i = 0x71A then 0x0B else if i = 0x71C then 0x5D else
  if i = 0x71B then 0x0C else if i = 0x71D then 0x5C else if i = 0x3A1 then 0 else r i

theorem mid_off (r : Ram) : Off r (mid r) := fun i hi => by
  simp only [across, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hi
  unfold mid
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h6, ite_eq_right h5, ite_eq_right h7, ite_eq_right h8]

theorem mid_cells (r : Ram) : mid r 0x6D = 0x0B ∧ mid r 0x86 = 0xC1 ∧ mid r 0x400 = 0x7F ∧ mid r 0x71A = 0x0B ∧ mid r 0x71C = 0x5D ∧ mid r 0x71B = 0x0C ∧ mid r 0x71D = 0x5C ∧ mid r 0x3A1 = 0 := by
  simp (config := { decide := true }) only [mid, ite_true, ite_false, and_self]
theorem mid_place (r : Ram) : placeR (mid r) = 770431 := by
  obtain ⟨a, b, c, _⟩ := mid_cells r
  unfold placeR; rw [a, b, c]; decide
theorem mid_left (r : Ram) : (hc (mid r)).L = 2909 := by
  obtain ⟨_, _, _, a, b, _⟩ := mid_cells r
  simp only [hc, HC.L, a, b]; decide
theorem mid_edge (r : Ram) : Stride.edge (hc (mid r)) = true := by
  obtain ⟨_, _, _, a, b, c, d, e⟩ := mid_cells r
  simp only [Stride.edge, hc, HC.L, HC.R, a, b, c, d, e]; decide
theorem mid_inside (r : Ram) : Inside (mid r) := by
  obtain ⟨a, b, _, c, d, _⟩ := mid_cells r
  simp only [Inside, hc, HC.D, HC.P, HC.L, a, b, c, d]; decide

/-- **What is asked at his routine**, on the screen: `Moves` without its edges. -/
structure Strolls (r : Ram) : Prop where
  dry : Fall.Dry r
  engine : r 0x0E = 8
  one : r 0xB5 = 1
  land : r 0x74E ≠ 0
  falls : Fall.Falls r
  row : r 0x1D = 0 → (airOf r).p &&& 0xF00 = 0
  speed : speedOk (r 0x57) = true

theorem mid_air (r : Ram) : airOf (mid r) = airOf r := airOf_congr fun i hi => mid_off r i (by revert i; decide)

theorem Strolls.mid (M : Strolls r) : Moves (mid r) where
  dry := ⟨(mid_off r _ (by decide)).trans M.dry.swim, (mid_off r _ (by decide)).trans M.dry.spring⟩
  engine := (mid_off r _ (by decide)).trans M.engine
  one := (mid_off r _ (by decide)).trans M.one
  land := by rw [mid_off r _ (by decide)]; exact M.land
  falls := M.falls.congr fun i hi => mid_off r i (by revert i; decide)
  row := by rw [mid_air, mid_off r _ (by decide)]; exact M.row
  speed := by rw [mid_off r _ (by decide)]; exact M.speed
  edge := mid_edge r
  world := by rw [mid_left]; decide
  inside := mid_inside r

/-- What of his routine is his height: from `mid r` he comes to the same. -/
structure Midway (r q x : Ram) : Prop where
  sink : Sink (mid r) x
  vert : ∀ i ∈ vert, x i = q i
  engine : x 0x0E = 8

theorem Sink.mid (S : Sink r q) : Midway r q (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) := by
  have n : r 0x0E ≠ 0x0B := by rw [S.engine]; decide
  have v (i : UInt16) (hi : i ∈ Soon.vert) : q i = moveRam (Soon.mid r) i := (S.move i (by revert i; decide)).trans ((mid_off r).vert n i hi).symm
  have o (i : UInt16) (hi : i ∉ across) := mid_off r i hi
  refine ⟨⟨⟨(o _ (by decide)).trans S.dry.swim, (o _ (by decide)).trans S.dry.spring⟩, (o _ (by decide)).trans S.engine, by rw [o _ (by decide)]; exact S.state,
    by rw [o _ (by decide)]; exact S.speed, fun i _ => ?_, by rw [o _ (by decide)]; exact S.page, ?_⟩, fun i hi => ite_eq_left hi, ?_⟩
  · show (if i ∈ Soon.vert then q i else _) = _
    split
    · rename_i hi; exact v i hi
    · rfl
  · show (if _ then q 0xB5 else _) ≤ 1
    rw [ite_eq_left (by decide)]; exact S.page'
  · show (if _ then q 0x0E else _) = 8
    rw [ite_eq_right (by decide)]
    have a : moveRam (Soon.mid r) 0x0E = xPhysApply (source (Soon.mid r)) 0x0E := by
      rw [Stride.moveRam_eq]
      unfold scrollApply
      simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      show mvConc _ 0x0E = _
      unfold mvConc
      split
      · rw [onGroundApply_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]
      split
      · rw [jumpSwim_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]
      · rw [falling_keep _ _ (by decide), Ram.set_ne _ _ (by decide)]
    rw [a, pre_same _ _ (by decide), o _ (by decide)]; exact S.engine

theorem mid_airy (a : Airy r) : Airy (mid r) := a.keeps (fun i hi => mid_off r i (by revert i; decide)) (.inl (mid_off r _ (by decide)))
theorem mid_grounded (h : r 0xB5 = 1 → Grounded r) (one : mid r 0xB5 = 1) : Grounded (mid r) := by
  have g := h ((mid_off r _ (by decide)).symm.trans one)
  exact ⟨by rw [mid_air, mid_off r _ (by decide)]; exact g.air, by rw [mid_air, mid_off r _ (by decide)]; exact g.floor⟩
theorem mid_lifted (h : Lifted r) : Lifted (mid r) := fun one up => by
  rw [mid_air, mid_place]
  refine (h ((mid_off r _ (by decide)).symm.trans one) ?_).imp id fun ⟨j, _, k⟩ => ⟨j, by omega, k⟩
  unfold Rising at up ⊢
  rwa [mid_air, mid_off r _ (by decide)] at up

theorem Midway.lower {x : Ram} (M : Midway r q x) (h : Lower q e) : Lower x e :=
  ⟨h.1.trans (M.vert _ (by decide)).symm, h.2.1.trans (M.vert _ (by decide)).symm, by rw [M.vert _ (by decide)]; exact h.2.2⟩

/-- **His footing behind the frame**, as `Strike.grounded`, wherever he is on the screen. -/
theorem Strolls.grounded (sink : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (g : Strike q e) (engine : q 0x0E = 8)
    (state : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (off : e 0x0E ≠ 4) (h : r 0xB5 = 1 → Grounded r) : (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 := by
  have M := sink.mid
  generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
  have st : x 0x1D = q 0x1D := M.vert _ (by decide)
  have low := M.lower (g.low.resolve_right off)
  have t : Tread (Soon.mid r) x e := {
    sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := low
    floor := fun one lo hi down => by
      have k := (g.sunk ⟨engine, (M.vert _ (by decide)).symm.trans one, state, by rw [← M.vert _ (by decide)]; exact lo, by rw [← M.vert _ (by decide)]; exact hi,
        by rw [← M.vert _ (by decide)]; exact down⟩).resolve_right off
      exact ⟨k.stands, k.height⟩ }
  exact ⟨t.grounded (mid_grounded h), t.page⟩

/-- **How he may rise behind the frame**, as `Rides.lifted`, wherever he is on the screen, short of pixel 3012. -/
theorem Strolls.lifted (sink : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (low : Lower q e) (rises : Unsped q e ∨ Stomps q e)
    (h : r 0xB5 = 1 → Grounded r) (L : Lifted r) (ground : e 0xB5 = 1 → Grounded e) (short : placeR e < 771072) : Lifted e := by
  have M := sink.mid
  generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
  have g : Rides (Soon.mid r) x e := {
    sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := M.lower low
    rises := rises.imp
      (fun U one lo up => by
        rw [M.vert _ (by decide)] at one lo
        rw [U one lo up]; exact (airOf_congr fun i hi => M.vert i (by revert i; decide)).symm)
      fun S => ⟨by rw [mid_place]; decide, S.up, ⟨by rw [M.vert _ (by decide)]; exact S.pull.1, by rw [M.vert _ (by decide)]; exact S.pull.2⟩, by rw [M.vert _ (by decide)]; exact S.fell⟩ }
  exact g.lifted (mid_grounded h) (mid_lifted L) ground (by rw [mid_place]; omega)

#print axioms Off.vert
#print axioms Strolls.grounded
#print axioms Strolls.lifted
end Smb.Level.Surface.Soon

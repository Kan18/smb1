import Smb.Bound.LaunchController

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement Smb.Sim

def prepared (r : Ram) : Ram := msPreApply (ctrlInApply r)

def jumpState (r : Ram) (i : In) : S := Movement.jumpStart (heldA i) (tR r).s

def speedState (r : Ram) (i : In) : S :=
  timerSet (effectiveLR i (tR r).s) i.b (jumpState r i)

private theorem jump_terrain (r : Ram) (dry : r 0x704 = 0) (spring : r 0x70E = 0) :
    tR (jumpApply r) = {tR r with s := Movement.jumpStart (r 0x0A &&& 0x80) (tR r).s} := by
  rw [← jump_project r dry spring]
  unfold jumpApply; split <;> rfl

private theorem x_terrain (r : Ram) (land : r 0x74E ≠ 0) :
    tR (xPhysApply r) = {tR r with s := timerSet (r 0x0C) (r 0x0A &&& 0x40 != 0) (tR r).s} := by
  rw [← xphysics_project r land]
  unfold xPhysApply; rfl

private def carriedCells : List UInt16 := [0x6FC,0x0A,0x0C,0x0E,0x704,0x70E,0x70B,0x74E]

private theorem jump_carried (r : Ram) (a : UInt16) (ha : a ∈ carriedCells) :
    jumpApply (crouchApply r) a = r a := by
  unfold jumpApply
  simp only [carriedCells,List.mem_cons,List.not_mem_nil,or_false] at ha
  split <;> rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem prepared_carried (r : Ram) (a : UInt16)
    (ha : a ∈ ([0x6FC,0x0A,0x0C,0x0E,0x704,0x70E,0x70B,0x74E] : List UInt16)) :
    prepared r a = ctrlInApply r a := by
  let j := jumpApply (crouchApply (ctrlInApply r))
  change xPhysApply j a = _
  have keep := jump_carried (ctrlInApply r) a ha
  apply Eq.trans _ keep
  unfold xPhysApply
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Complete terrain projection and physical limits after input decoding,
crouching, jump initialization and the X_Physics call. -/
theorem prepared_project (r : Ram) (engine : r 0x0E = 8) (land : r 0x74E ≠ 0)
    (dry : r 0x704 = 0) (spring : r 0x70E = 0) :
    let i := padInput (r 0x6FC) (r 0x783 != 0)
    tR (prepared r) = {tR r with s := speedState r i} ∧
      readParameters (prepared r) = parameters (effectiveLR i (tR r).s) i.b (jumpState r i) := by
  let c := ctrlInApply r
  let q := crouchApply c
  let j := jumpApply q
  let i := padInput (r 0x6FC) (r 0x783 != 0)
  have ckeep (a : UInt16) (ha : a ∈ ([0x0E,0x74E,0x704,0x70E] : List UInt16)) : c a = r a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> exact ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,ca,cb,cl⟩ := ctrl_inputs r engine land
  have qkeep {a : UInt16} (h : (a == 0x714) = false) : q a = c a := crouch_read c h
  have qdry : q 0x704 = 0 := (qkeep (by decide)).trans ((ckeep 0x704 (by decide)).trans dry)
  have qspring : q 0x70E = 0 := (qkeep (by decide)).trans ((ckeep 0x70E (by decide)).trans spring)
  have qa : q 0x0A &&& 0x80 = heldA i := by rw [qkeep (a := 0x0A) (by decide)]; exact ca
  have jump : tR j = {tR r with s := jumpState r i} := by
    rw [show tR j = _ from jump_terrain q qdry qspring,
      show tR q = tR r from (crouch_terrain c).trans (ctrl_terrain r),qa]
    rfl
  have keep (a : UInt16) (ha : a ∈ carriedCells) : j a = c a := jump_carried c a ha
  have jl : j 0x74E ≠ 0 := by rwa [keep _ (by decide), ckeep _ (by decide)]
  have je : j 0x0E ≠ 7 := by rw [keep _ (by decide), ckeep _ (by decide), engine]; decide
  have lr : j 0x0C = effectiveLR i (tR r).s := (keep _ (by decide)).trans cl
  have b : (j 0x0A &&& 0x40 != 0) = i.b := by rw [keep _ (by decide)]; exact cb
  change tR (xPhysApply j) = _ ∧ readParameters (xPhysApply j) = _
  rw [x_terrain _ jl,parameters_project _ jl je,jump,lr,b]
  exact ⟨rfl,rfl⟩

#print axioms prepared_project
end Smb.Bound.LaunchMotion

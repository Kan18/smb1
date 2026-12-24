import Smb.Model.Game.RoomContactGuard
import Smb.Model.Game.RoomContactWindow

/-! Adapted from old Routine/BonusL1 (roomTile, sideAct_tile) and
BonusL2Geometry (room_tiles). Classify probes on the live RoomBuf directly. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Movement Smb.Goal.BonusFaithDP Smb.Goal.BonusRoom Smb.Routine
open Smb.Model.Play BonusFoot BonusBG
open BonusCoinLink (tR bufMapOf)
/-- The bonus room's metatiles (and a bumped brick's `$23`). -/
def roomTile (c : UInt8) : Bool :=
  c == 0 || c == 0x54 || c == 0x52 || c == 0x23 || c == 0xC2 || c == 0xC3 || c == 0x14 || c == 0x15 ||
  (0x1C ≤ c && c ≤ 0x21)

theorem roomTile_ok (c : UInt8) (h : roomTile c = true) :
    climbT c = false ∧ c ≠ 0xC5 ∧ c ≠ 0x67 ∧ c ≠ 0x68 ∧ c ≠ 0xFF ∧ c ≠ 0x10 ∧ c ≠ 0x11 ∧ c ≠ 0x6C := by
  rw [← climbable_eq]
  simp only [roomTile, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [climbable, climbExt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert h <;> bv_decide
theorem sideAct_tile {t : T} {L R c d : UInt8} (h : sideAct t L R = some (c, d)) : c = L ∨ c = R := by
  unfold sideAct at h
  split at h
  · cases h
  · split at h
    · cases h; exact Or.inl rfl
    · split at h
      · cases h; exact Or.inr rfl
      · cases h
private theorem room_tiles : ∀ c : Fin 32, ∀ r : Fin 13, roomTile (bonusMap.tile c r) = true := by native_decide

theorem probe {B} (room : RoomBuf B) (t : T) (x y : Nat) : roomTile (tileAt B t x y) = true := by
  rcases room.at t x y with e|e|e <;> rw [e]
  · rw [tileAt_eq]
    split
    · decide
    · next hr =>
      by_cases hc : (t.pixel+x)/16 < 32
      · exact room_tiles ⟨_,hc⟩ ⟨_,by omega⟩
      · rw [BonusMapKeep.bonusMap_oob _ _ (by omega) (by omega)]; decide
  · decide
  · decide

private theorem normal {B t} (room : RoomBuf B) (miss : footTakes B t = false) : NormalFeet B t := by
  have l : roomTile (leftFoot B t) = true := probe room _ _ _
  have r : roomTile (rightFoot B t) = true := probe room _ _ _
  have ok : roomTile (bif leftFoot B t == 0 then rightFoot B t else leftFoot B t) = true := by
    cases leftFoot B t == 0 <;> assumption
  obtain ⟨_,a,b,c,_⟩ := roomTile_ok _ ok
  exact ⟨miss,a,b,c,fun h => (roomTile_ok _ l).2.2.2.2.2.1 h.1⟩

/-- 1-1 supplies the probe facts everywhere on the live room map. -/
theorem room_supported {B} (room : RoomBuf B) (t : T) : Supported B t := by
  refine ⟨normal room,?_⟩
  intro _ u _ c d scan
  have hot : roomTile c = true := by
    unfold side at scan
    rcases sideAct_tile scan with e|e <;> rw [e] <;> exact probe room _ _ _
  obtain ⟨cl,_,a,b,f,_⟩ := roomTile_ok _ hot
  exact ⟨cl,a,b,f⟩

theorem classify {r : Ram} (h : Start r) (room : RoomBuf (bufMapOf r)) {down : Bool}
    (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1) :
    Quiet r ∨ ∃ v, predictAt r = some v :=
  classify_supported h (room_supported room _) nf

-- Adapted from old Routine/BonusL2HeadRegion, now entirely at the map layer.
/-- At the pre-collision position a rising player may travel above or beside the platform. -/
def HeadRegion (x y : Nat) : Prop :=
  8 ≤ x ∧ 32 ≤ y ∧ y ≤ 176 ∧ (y < 142 ∨ x < 56 ∨ 168 ≤ x)

private def noBumpTile (v : UInt8) : Bool := v == 0 || coinT v || solidT v

private theorem clear_cells : ∀ c : Fin 17, ∀ r : Fin 11, 1 ≤ c.val → 1 ≤ r.val →
    (r.val < 8 ∨ c.val < 4 ∨ 10 < c.val) → noBumpTile (bonusMap.tile c.val r.val) = true := by
  native_decide

private theorem rows : ∀ y : Fin 177, 32 ≤ y.val →
    1 ≤ rowNat y.val 18 / 16 ∧ rowNat y.val 18 / 16 ≤ 10 ∧
    (y.val < 142 → rowNat y.val 18 / 16 < 8) := by native_decide

theorem clear_of_region {B : Map} (room : RoomBuf B) (p : T) (px : p.pixel < 256)
    (region : 128 ≤ p.s.vy → 4 ≤ p.s.y &&& 15 → p.t784 = 0 → HeadRegion p.pixel p.s.y.toNat) :
    ClearHead B p := by
  intro _ rise nib timer
  obtain ⟨xl,yl,yh,sep⟩ := region rise nib timer
  let c := (p.pixel + 8) / 16
  let row := rowNat p.s.y.toNat 18 / 16
  have ⟨rl,rh,rt⟩ := rows ⟨p.s.y.toNat,by omega⟩ yl
  dsimp only at rl rh rt
  have good := clear_cells ⟨c,by dsimp [c]; omega⟩ ⟨row,by dsimp [row]; omega⟩
    (by dsimp [c]; omega) rl (by dsimp [row,c]; rcases sep with h|h|h <;> first | exact Or.inl (rt h) | omega)
  have live : noBumpTile (B.tile c row) = true := by
    obtain ⟨m,bounce,coins⟩ := room
    have hr : row < 13 := by dsimp [row]; omega
    rcases bounce c row hr with eq | ⟨_,eq⟩
    · rw [eq]
      rcases coins c row hr with eq | ⟨_,eq⟩
      · rw [eq]; exact good
      · rw [eq]; decide
    · rw [eq]; decide
  simp only [noBumpTile,Bool.or_eq_true,beq_iff_eq] at live
  dsimp only
  rw [tileAt_eq]
  split
  · exact .inl rfl
  · exact or_assoc.mp live

#print axioms clear_of_region
#print axioms room_supported
#print axioms classify
end Smb.Model.Game.RoomContact

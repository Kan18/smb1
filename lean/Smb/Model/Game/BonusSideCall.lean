import Smb.Model.Game.BonusSideReturn

namespace Smb.Model.Game.BonusFoot
set_option maxRecDepth 12000
open Smb Smb.Sim Smb.Sim.Bgc Smb.Routine Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin

def feet (B : Map) (t : T) := feetV false t (leftFoot B t) (rightFoot B t)
def side (B : Map) (t : T) := sideAct t (tileAt B t 2 24) (tileAt B t 13 24)

/-- The four tile exclusions are the ROM's special foot actions, outside the bonus room. -/
structure NormalFeet (B : Map) (t : T) : Prop where
  miss : footTakes B t = false
  noAxe : (bif leftFoot B t == 0 then rightFoot B t else leftFoot B t) ≠ 0xC5
  noSpring1 : (bif leftFoot B t == 0 then rightFoot B t else leftFoot B t) ≠ 0x67
  noSpring2 : (bif leftFoot B t == 0 then rightFoot B t else leftFoot B t) ≠ 0x68
  noPipe : ¬ (leftFoot B t = 0x10 ∧ rightFoot B t = 0x11)

private theorem side_motion {B : Map} {t : T} {c d : UInt8} (high : t.s.y < 207)
    (scan : side B t = some (c,d)) (coin : coinT c = true) :
    sides t (tileAt B t 2 24) (tileAt B t 13 24) = t := by
  unfold side at scan
  rw [sides_small _ _ _ high,scan]
  rcases (show c = 0xC2 ∨ c = 0xC3 by simpa [coinT] using coin) with rfl|rfl
  · exact sideHit_C2 t d
  · exact sideHit_C3 t d

set_option maxRecDepth 12000 in
theorem side_tail {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r) {t u : T} (fs : NormalFeet (bufMapOf r) t)
    (spring : r 0x70E = 0) (speed : t.s.v ≠ 0x80) (high : t.s.y < 207)
    (reaches : feet (bufMapOf r) t = some u) (pg : u.pos >>> 16 = 0) (yh : u.s.y < 207)
    {c d : UInt8} (scan : side (bufMapOf r) u = some (c,d)) (coin : coinT c = true) :
    Tail P r t u (sideCell u (bufMapOf r)) (280 + (6 + (8 + (100 + (100 + (8 + (100 + 100))))) + (40 + 568))) := by
  intro v hv h300 exactRam
  have saved := prefix_saved exactRam
  apply Reach.trans (l1FootRest_saved 0xB15D (fun a ha e => by subst a; revert ha; decide) 0xF5 r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (rom_byte image _ (by decide) (by native_decide)) (pickup_code image)
    h.page spring false t r high speed fs.miss fs.noAxe fs.noSpring1 fs.noSpring2 fs.noPipe v hv)
  rintro w ⟨⟨frame,blocks,(⟨_,stops,_⟩|⟨pc,someU,eb,vr,keep⟩)⟩,kept⟩
  · change feet (bufMapOf r) t = none at stops
    rw [reaches] at stops; contradiction
  · change feet (bufMapOf r) t = some (tR w.ram) at someU
    have eq := Option.some.inj (someU.symm.trans reaches)
    have pre : SidePre 0xF5 r P u r w := ⟨frame,pc,eq,eb,blocks,keep⟩
    have bound : w.ram 0x300 ≤ 0xE0 := by rw [vr,h300]; exact h.vram
    apply (l1SideCoin_saved 0xB15D (fun a ha e => by subst a; revert ha; decide) 0xF5 r P
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) u r yh pg w pre
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (by decide) bound h.player c d scan coin).imp
    rintro z ⟨sideKeep,fr,pc',mv,zero,unchanged⟩
    exact ⟨fr,pc',mv.trans (side_motion yh scan coin),zero,unchanged,
      fun i hi => (sideKeep rfl i hi).trans ((kept rfl i hi).trans (saved i hi))⟩

end Smb.Model.Game.BonusFoot

import Smb.Model.Game.RoomContactMechanics

/-! A map-independent precondition for the two non-bump paths. Adapted
from old Routine/BonusL2HeadRegion and current BonusFoot.old_head_miss.
Use the actual head tile, so the caller need not supply a ROM predicate. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Movement Smb.Model.Play Smb.Routine BonusFoot
open BonusCoinLink (bufMapOf tR)

structure Ready (r : Ram) : Prop where
  enabled : r 0x716 = 0
  engine : r 0x0E = 8
  dry : r 0x704 = 0
  small : r 0x754 = 1
  crouch : r 0x714 = 0
  page : r 0x6D = 0
  ypage : r 0xB5 = 1
  high : r 0xCE < 207
  area : r 0x74E ≠ 0
  player : r 0x753 = 0
  vram : r 0x300 ≤ 0xE0

/-- A falling player, an unaligned probe and an active timer need no tile
restriction. Otherwise the head can see air, a coin or a solid ceiling. -/
def ClearHead (B : Map) (p : T) : Prop :=
  16 ≤ p.s.y → 128 ≤ p.s.vy → 4 ≤ p.s.y &&& 15 → p.t784 = 0 →
    let c := tileAt B p 8 18
    c = 0 ∨ coinT c = true ∨ solidT c = true

private theorem probe_eq {r : Ram} (h : Ready r) (lo : 16 ≤ r 0xCE) :
    headTile BonusHead.rom (bgRam r) 2 = tileAt (bufMapOf r) (tR r) 8 18 := by
  have keep := bgRam_keep r
  have page : bgRam r 0x6D = 0 := (keep _ (by decide) (by decide)).trans h.page
  have y : bgRam r 0xCE = r 0xCE := keep _ (by decide) (by decide)
  have tile := (headTile_tileAt (prg := BonusHead.rom)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide))
    (bgRam r) page (by rw [y]; exact lo) (by rw [y]; exact h.high)).1
  rw [tile,bufMapOf_bgRam]
  apply BonusBG.tileAt_congr
  · simp (disch := decide) only [tR,bgRam_keep]
  · exact y

theorem Ready.contact {r : Ram} (h : Ready r) (speed : r 0x57 ≠ 128)
    (clear : ClearHead (bufMapOf r) (tR r)) :
    (Start r ∧ r 0x57 ≠ 128) ∨ BonusHead.HeadRoom r := by
  have probed := headProbed_small (prg := BonusHead.rom) (codeAt_of_matches _ _ _ (by native_decide))
    (bgRam r) ((bgRam_keep r _ (by decide) (by decide)).trans h.small)
    ((bgRam_keep r _ (by decide) (by decide)).trans h.crouch)
  rw [bgRam_keep r _ (by decide) (by decide)] at probed
  cases coin : headCoin BonusHead.rom (bgRam r) 2 with
  | true =>
    simp only [headCoin,probed,Bool.and_eq_true,decide_eq_true_eq] at coin
    obtain ⟨lo,c⟩ := coin
    rw [probe_eq h lo,coinTile_eq] at c
    exact .inr ⟨h.enabled,h.engine,h.dry,h.small,h.crouch,h.page,h.ypage,lo,h.high,h.vram,h.player,c⟩
  | false =>
    refine .inl ⟨⟨h.enabled,h.engine,h.dry,h.small,h.crouch,h.page,h.ypage,h.high,h.area,
      h.player,h.vram,coin,?_⟩,speed⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    simp (disch := decide) only [headHit,headBlocked,probed,bgRam_keep,Bool.and_eq_true,
      decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at hit
    obtain ⟨⟨⟨⟨⟨⟨⟨lo,nz⟩,nc⟩,rise⟩,nib⟩,ns⟩,_⟩,timer⟩ := hit
    rw [probe_eq h lo] at nz nc ns
    rw [coinTile_eq] at nc
    rw [solidTile_eq] at ns
    rcases clear lo rise nib timer with z|c|s
    · exact nz z
    · rw [c] at nc; contradiction
    · rw [s] at ns; contradiction

#print axioms Ready.contact
end Smb.Model.Game.RoomContact

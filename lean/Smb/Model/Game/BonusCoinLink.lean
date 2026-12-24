import Std.Tactic.BVDecide
import Smb.Plain
import Smb.Run
import Smb.Exec.Game.Replay
import Smb.Model.Game.BonusRoomData
import Smb.Sim.Stage

/-! The collision-stage input to routine 8. The map projection and probe proof are
adapted from old BonusMStepCompose; rowN is from BonusBG. Here the left side
uses the compiled probe and cartridge selected by Fns0.full. -/
namespace Smb.Model.Game.BonusCoinLink
open Smb.Goal.BonusRoom Smb.Movement Smb.Exec.Play Smb.Exec.Routine Smb.Model.Play Smb.Sim

def rowNat (n a : Nat) : Nat := (((n + a) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF
def rowN (y : UInt8) (a : Nat) : Nat := rowNat y.toNat a

/-- The buffer cell of a column (0–31) and a row (0–12). -/
def cellAddr (c r : Nat) : UInt16 := (if c % 32 < 16 then 0x500 else 0x5D0) + (c % 16 + r * 16).toUInt16

/-- The block buffer as a map. -/
def bufMapOf (ram : UInt16 → UInt8) : Map :=
  ⟨0, ⟨((List.range 416).map fun k => ram (cellAddr (k / 13) (k % 13))).toArray⟩⟩

theorem tile_bufMap (ram : UInt16 → UInt8) (c r : Nat) (hc : c < 32) (hr : r < 13) :
    (bufMapOf ram).tile c r = ram (cellAddr c r) := by
  unfold Map.tile bufMapOf
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
  have hi : c * 13 + r < 416 := by omega
  show (((List.range 416).map fun k => ram (cellAddr (k / 13) (k % 13))).toArray)[c * 13 + r]! = _
  rw [getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  congr 2
  · omega
  · omega

/-! ## Columns and rows, by cases -/

/-- `BlockBufferCollision`'s column on page 0, from the X position and the adder. -/
def colR (x xa : UInt8) : UInt8 :=
  let c : UInt8 := bif xa.toUInt16 + x.toUInt16 > 0xFF then 1 else 0
  ((c &&& 1) <<< 4) ||| ((xa + x) >>> 4)

set_option maxRecDepth 100000 in
theorem col_cases : ∀ x : Fin 256, ∀ xa : Fin 16,
    let cN := (x.val + xa.val) / 16
    cN < 32 ∧ (cN % 16 = (colR (UInt8.ofNat x.val) (UInt8.ofNat xa.val) &&& 15).toNat) ∧
    ((cN % 32 < 16) = (colR (UInt8.ofNat x.val) (UInt8.ofNat xa.val) >>> 4 = 0)) := by
  native_decide

/-- `BlockBufferCollision`'s row offset. -/
def rowR (y ya : UInt8) : UInt8 := ((y + ya) &&& 0xF0) - 0x20

set_option maxRecDepth 100000 in
theorem row_cases : ∀ y : Fin 256, ∀ ya : Fin 64, rowNat y.val ya.val < 0xD0 →
    rowNat y.val ya.val / 16 < 13 ∧ rowNat y.val ya.val / 16 * 16 = (rowR (UInt8.ofNat y.val) (UInt8.ofNat ya.val)).toNat := by
  native_decide

theorem toUInt16_add8 (a b : UInt8) : (a.toNat + b.toNat).toUInt16 = a.toUInt16 + b.toUInt16 := by
  apply UInt16.toNat_inj.mp
  have ha := UInt8.toNat_lt a; have hb := UInt8.toNat_lt b
  simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat', UInt16.toNat_add, UInt8.toNat_toUInt16]
  try omega

/-- **A probe of `BlockBufferCollision` reads what `tileAt` reads** on the buffer as a map: on page 0, with the
probe's offsets small and its row on screen. -/
theorem bbTile_tileAt (prg ram : UInt16 → UInt8) (k : UInt8) (t : T)
    (hpx : t.pixel = (ram 0x86).toNat) (hy : t.s.y = ram 0xCE) (hpage : ram 0x6D = 0)
    (hxa : bbXAdd prg k < 16) (hya : bbYAdd prg k < 0x40)
    (hrow : rowNat (ram 0xCE).toNat (bbYAdd prg k).toNat < 0xD0) :
    bbTile prg ram 0 k = tileAt (bufMapOf ram) t (bbXAdd prg k).toNat (bbYAdd prg k).toNat := by
  change _ = (if rowN t.s.y (bbYAdd prg k).toNat ≥ 0xD0 then 0 else (bufMapOf ram).tile ((t.pixel + (bbXAdd prg k).toNat) / 16) (rowN t.s.y (bbYAdd prg k).toNat / 16))
  rw [hpx, hy]
  simp only [rowN]
  have hn : ¬ (rowNat (ram 0xCE).toNat (bbYAdd prg k).toNat ≥ 0xD0) := by omega
  simp only [hn, ite_false]
  have hxa' : (bbXAdd prg k).toNat < 16 := by have := UInt8.lt_iff_toNat_lt.mp hxa; simpa using this
  have hya' : (bbYAdd prg k).toNat < 64 := by have := UInt8.lt_iff_toNat_lt.mp hya; simpa using this
  obtain ⟨hc32, hcm, hcl⟩ := col_cases ⟨(ram 0x86).toNat, UInt8.toNat_lt _⟩ ⟨(bbXAdd prg k).toNat, hxa'⟩
  obtain ⟨hr13, hrr⟩ := row_cases ⟨(ram 0xCE).toNat, UInt8.toNat_lt _⟩ ⟨(bbYAdd prg k).toNat, hya'⟩ hrow
  simp only [UInt8.ofNat_toNat] at hcm hcl hrr
  rw [tile_bufMap _ _ _ hc32 hr13]
  unfold bbTile cellAddr
  congr 1
  rw [hcm, hrr, toUInt16_add8]
  have e86 : bbXPos ram 0 = ram 0x86 := rfl
  have eCE : bbYPos ram 0 = ram 0xCE := rfl
  have e6D : bbPage ram 0 = 0 := hpage
  unfold bbAddr bbLo bbRow bbColumn bbXSum
  rw [e86, eCE, e6D]
  simp only [colR, rowR] at hcl ⊢
  generalize ram 0x86 = X at *
  generalize ram 0xCE = Y at *
  generalize bbXAdd prg k = XA at *
  generalize bbYAdd prg k = YA at *
  by_cases hc : ((((bif XA.toUInt16 + X.toUInt16 > 0xFF then (1 : UInt8) else 0) &&& 1) <<< 4 |||
      (XA + X) >>> 4) >>> 4 = 0)
  · rw [ite_eq_left (by rw [hcl]; exact hc)]
    revert hc hxa hya; bv_decide
  · rw [ite_eq_right (by rw [hcl]; exact hc)]
    revert hc hxa hya; bv_decide


/-- On a head pickup in the old small-player map, the current collision field
delegates the whole result to the open function. Coordinates refer to bgcPre. -/
theorem full_head_coin (G : Fns0) (r : Ram) (t : T)
    (go : bgcGo r = true) (small : bgcY (bgcPre r) = 2)
    (probed : headProbed cart (bgcPre r) = true)
    (px : t.pixel = ((bgcPre r) 0x86).toNat) (y : t.s.y = bgcPre r 0xCE)
    (page : bgcPre r 0x6D = 0) (row : rowN t.s.y 18 < 208)
    (hit : coinT (tileAt (bufMapOf (bgcPre r)) t 8 18) = true) :
    G.full.bgc r = G.bgc r := by
  have xa : bbXAdd cart (bbOffset cart 2) = 8 := by native_decide
  have ya : bbYAdd cart (bbOffset cart 2) = 18 := by native_decide
  have addr := bbTile_tileAt cart (bgcPre r) (bbOffset cart 2) t px y page
    (by rw [xa]; decide) (by rw [ya]; decide) (by simpa [ya, rowN, y] using row)
  rw [xa, ya] at addr
  have h : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = true := by
    simpa [headCoin, headTile, small, probed, addr, coinTile, coinT] using hit
  have off : bgcOk r = false := by simp [bgcOk, go, h]
  simp [Fns0.full, off]

/-! The following map and motion projections use old BonusL1Head. CoinMono,
sideWindow, takeCell and CoinGone are the old BonusFaithDP/BonusFaithDPBounds definitions. -/

theorem cellAddr_in (c r : Nat) (hr : r < 13) : 0x500 ≤ cellAddr c r ∧ cellAddr c r ≤ 0x69F := by
  unfold cellAddr
  have h1 : c % 16 + r * 16 < 208 := by omega
  have e : (c % 16 + r * 16).toUInt16.toNat = c % 16 + r * 16 := by
    simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat']; omega
  split
  · constructor
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, e]; simp; omega
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, e]; simp; omega
  · constructor
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, e]; simp; omega
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, e]; simp; omega

/-- Two RAMs with the same block buffer give the same map. -/
theorem bufMapOf_congr {r r' : UInt16 → UInt8} (h : ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → r' i = r i) :
    bufMapOf r' = bufMapOf r := by
  unfold bufMapOf
  congr 3
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  obtain ⟨a, b⟩ := cellAddr_in (k / 13) (k % 13) (Nat.mod_lt _ (by decide))
  exact h _ a b

def tR (ram : UInt16 → UInt8) : T :=
  { s := { v := ram 0x57, f := ram 0x705, abs := ram 0x700, face := ram 0x33, move := ram 0x45, st := ram 0x1D,
           t783 := ram 0x783, r703 := ram 0x703, y := ram 0xCE, ysub := ram 0x416, vy := ram 0x9F, vf := ram 0x433,
           g := ram 0x709, gfall := ram 0x70A, y0 := ram 0x708, rise := ram 0x706, prevA := ram 0x0D &&& 0x80 },
    pos := (ram 0x6D).toUInt32 <<< 16 ||| (ram 0x86).toUInt32 <<< 8 ||| (ram 0x400).toUInt32,
    yh := ram 0xB5, coll := ram 0x490, t784 := ram 0x784, evt := 0 }

@[inline] def sideWindow (y vy : UInt8) (pixel : Nat) : Bool :=
  128 ≤ y && y ≤ 135 &&
    (0x80 ≤ vy || y ≤ 132 ||
      (bonusMap.tile ((pixel + 3) / 16) 8 == 0 && bonusMap.tile ((pixel + 12) / 16) 8 == 0)) &&
    3 ≤ (pixel + 8) / 16 && (pixel + 8) / 16 ≤ 11

def CoinMono (B' B : Map) : Prop := ∀ col, coinT (B'.tile col 7) = true → coinT (B.tile col 7) = true

/-- The coin the faithful collision takes, as `(column, row)`, from the state it sees (`collideF`'s `coreF`: the
head first, then the feet, then the side probes in `sideWindow`). Each pair tests the right cell only under an empty left cell. -/
def takeCell (B : Map) (p : T) : Option (Nat × Nat) :=
  if p.yh != 1 || p.s.y ≥ 0xCF then none
  else if p.s.y ≥ 0x10 && coinT (tileAt B p 8 0x12) then some ((p.pixel + 8) / 16, rowN p.s.y 0x12 / 16)
  else if coinT (tileAt B p 3 0x20) then some ((p.pixel + 3) / 16, rowN p.s.y 0x20 / 16)
  else if tileAt B p 3 0x20 == 0 && coinT (tileAt B p 0x0C 0x20) then some ((p.pixel + 0x0C) / 16, rowN p.s.y 0x20 / 16)
  else if sideWindow p.s.y p.s.vy p.pixel then
    if coinT (tileAt B p 2 0x18) then some ((p.pixel + 2) / 16, 7)
    else if tileAt B p 2 0x18 == 0 && coinT (tileAt B p 13 0x18) then some ((p.pixel + 13) / 16, 7)
    else none
  else none

/-- A row-7 coin the collision takes is gone afterwards. -/
def CoinGone (B : Map) (p : T) (B' : Map) : Prop := ∀ col, takeCell B p = some (col, 7) → coinT (B'.tile col 7) = false

/-- Every byte of both old projections is tracked by the current Stage. -/
theorem projections_agree {a b : Ram} (h : AgreeM a b) :
    bufMapOf a = bufMapOf b ∧ tR a = tR b := by
  constructor
  · apply bufMapOf_congr
    intro i lo hi
    apply h
    have inRange : (0x500 ≤ i && i ≤ 0x6A0) = true := by
      simp; exact ⟨lo, UInt16.le_trans hi (by decide)⟩
    simp [Smb.Sim.Mcell, inRange]
  · unfold tR
    simp only [h 0x57 (by decide), h 0x705 (by decide), h 0x700 (by decide),
      h 0x33 (by decide), h 0x45 (by decide), h 0x1D (by decide),
      h 0x783 (by decide), h 0x703 (by decide), h 0xCE (by decide),
      h 0x416 (by decide), h 0x9F (by decide), h 0x433 (by decide),
      h 0x709 (by decide), h 0x70A (by decide), h 0x708 (by decide),
      h 0x706 (by decide), h 0x0D (by decide), h 0x6D (by decide),
      h 0x86 (by decide), h 0x400 (by decide), h 0xB5 (by decide),
      h 0x490 (by decide), h 0x784 (by decide)]

/-- The old postconditions at a pair of machine stages carry over to the game RAM.
The motion argument is the common collision sample (before the probes). -/
theorem coin_observations_of_agree {a b r out : Ram} (hi : AgreeM a r) (ho : AgreeM b out)
    (p : T) (hm : CoinMono (bufMapOf b) (bufMapOf a))
    (hg : CoinGone (bufMapOf a) p (bufMapOf b)) :
    CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) p (bufMapOf out) := by
  rw [← (projections_agree hi).1, ← (projections_agree ho).1]
  exact ⟨hm, hg⟩

/-- Small Mario at the leftmost row-7 coin. A collision-entry sample only. -/
def sample : Ram := fun i =>
  if i = 0x0E then 8 else if i = 0x74E then 2 else if i = 0xB5 || i = 0x754 then 1
  else if i = 0x86 then 56 else if i = 0xCE then 126
  else if 0x500 ≤ i && i ≤ 0x69F then
    let oddBank := 0x5D0 ≤ i
    let k := i.toNat - (if oddBank then 0x5D0 else 0x500)
    bonusMap.tile ((if oddBank then 16 else 0) + k % 16) (k / 16)
  else 0

def sampleT : T := tR sample

/-- The first eligible branch of old takeCell picks (4,7). The current replay
fallback preserves the live coin at precisely that address. -/
theorem sample_head :
    (bufMapOf sample).data = bonusMap.data ∧
    takeCell (bufMapOf sample) sampleT = some (4, 7) ∧
    (sampleT.pixel + 8) / 16 = 4 ∧ rowN sampleT.s.y 18 / 16 = 7 ∧
    coinT (tileAt (bufMapOf sample) sampleT 8 18) = true ∧
    headCoin cart (bgcPre sample) (bgcY (bgcPre sample)) = true ∧
    bgcOk sample = false ∧
    Smb.Exec.Game.Replay.idG.full.bgc sample (cellAddr 4 7) = 0xC2 := by
  native_decide

/-- Run the actual JSR at $B15A to its caller continuation. -/
def sampleReturn : Smb.Plain :=
  let initial : Smb.Plain := ⟨⟨0xB15A, 0, 0, 0, 0xF7, 0x24⟩, sample, cart, 0, false⟩
  ((Smb.CPU.runTo 0xB15D 1200).run initial).2

theorem cartridge_head :
    sampleReturn.regs.pc = 0xB15D ∧ sampleReturn.regs.s = 0xF7 ∧ sampleReturn.bad = false ∧
    sampleReturn.ram (cellAddr 4 7) = 0 ∧
    coinT ((bufMapOf sampleReturn.ram).tile 4 7) = false := by
  native_decide

/-- The old BonusRangeDPShift head-coin successor, used by faithful_choices. -/
def c1 (t0 : T) : T :=
  if t0.s.st == 0 || t0.s.st == 3 then { t0 with s := { t0.s with st := 2 } } else t0

def cColl (t1 : T) : T := { t1 with coll := 0xFF }

/-- On this head pickup, the complete motion projection agrees with the early
collision return, and the cartridge clears exactly one of the 416 buffer cells. -/
theorem sample_motion_and_buffer :
    tR sampleReturn.ram = cColl (c1 sampleT) ∧
    ∀ i : Fin 416, let addr := (0x500 + i.val).toUInt16
      sampleReturn.ram addr = if addr = 0x574 then 0 else sample addr := by
  native_decide

theorem replay_fails_coinGone :
    ¬ CoinGone (bufMapOf sample) sampleT (bufMapOf (Smb.Exec.Game.Replay.idG.full.bgc sample)) := by
  intro gone
  have noCoin := gone 4 sample_head.2.1
  have present : coinT ((bufMapOf (Smb.Exec.Game.Replay.idG.full.bgc sample)).tile 4 7) = true := by
    native_decide
  rw [present] at noCoin
  contradiction

theorem cartridge_coinGone : CoinGone (bufMapOf sample) sampleT (bufMapOf sampleReturn.ram) := by
  intro c take
  rw [sample_head.2.1] at take
  cases take
  exact cartridge_head.2.2.2.2

#print axioms sample_motion_and_buffer
#print axioms projections_agree
#print axioms coin_observations_of_agree
#print axioms replay_fails_coinGone
#print axioms cartridge_coinGone
#print axioms cartridge_head
#print axioms full_head_coin
#print axioms sample_head
end Smb.Model.Game.BonusCoinLink

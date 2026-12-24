import Smb.Routine.PlayerBG
import Smb.Model.Play.Bgc

/-!
# The foot check's RAM, cell by cell (`footCheck_ram` read off on the covered paths)

`Smb.Routine.footCheck_call` (head check `GBBAdr` `$DCAB` through `ChkFootMTile`) is a raw `sym_summary`. Here each
model cell it writes is stated as a value of the entry RAM, on the paths `PlayerBG`'s call theorems cover (no head
coin, no head hit, no foot coin, no axe, no pipe entry) and without the jumpspring landing (`springLand`, left to
`bgcRest`). The paths, by the foot metatile `t` (`footTile`) and the speed after the head check (`headSpeed`):

* `lands` (`footSolid`, feet in rows 0–4): `$CE &= $F0`, `$9F = $433 = $484 = $1D := 0`.
* `impeded` (`footSolid`, rows 5–15): `$00 := $45`, `jmp ImpedePlayerMove`: `$490`, `$57`, `$785`, `$86`, `$6D` as
  `impedeRam ($45)`. The routine returns from there (no side check in the same run).
* `springHold` (ground under the feet but a jumpspring animating, `$70E ≠ 0`): `$1D := 0` (`InitSteP`).
* otherwise nothing of these but `$9F := headSpeed` (1 after a head bump).

`$709`, `$70E` (and `$6DB`, `$786`, outside the model) are written only by the jumpspring landing.
-/
namespace Smb.Sim.Bgc
open Smb.Routine

-- `footStop`, `springHold`, `springLand`: `Smb.Model.Play.Bgc` (namespace `Smb.Routine`).

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

section
variable (y sp : UInt8) (ram prg : UInt16 → UInt8)
  (htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6)
  (httbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
  (hhc : headCoin prg ram y = false) (hhh : headHit prg ram y = false)
  (hfc : footCoin prg ram y = false) (hfa : footAxeAt prg ram y = false)
  (hpe : pipeEntryAt prg ram y = false) (hsl : springLand prg ram y = false)

/-- The head check's `$9F`: 1 after a head bump, else unchanged. -/
theorem headPart_9F (htt : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
    (hh : headHit prg ram y = false) (hc : headCoin prg ram y = false) :
    headPart_ram y sp ram prg 0x9F = headSpeed prg ram y := by
  obtain ⟨h1, h2, h3, h4⟩ := htt
  revert hh hc
  sym_exec [headPart_ram, headPart_c0, headPart_c1, headPart_c2, headPart_c3, headPart_c4, headPart_c5, headPart_c6,
    headPart_c7, headPart_c8, headPart_c9, headPart_c10, headPart_c11, headPart_c12, headPart_c13, headPart_c14,
    headPart_c15, headPart_c16, headPart_c17, headPart_c18, headPart_c19, headPart_c20, headSpeed, headBumps,
    headHit, headCoin, headBlocked, headTile, headProbed, coinTile, solidTile, bbOffset, bbFlags, bbRam, bbYPos,
    bbYAdd, bbNybble, bbXPos, bbPage, bbTile_wr, bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs,
    bbLo_wrs, bbXSum_wrs, bbColumn_wrs, bne]
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

/-- The common proof of the cell lemmas: the head check's facts, the exclusions as bit-vector facts, then the
summary unfolded. -/
local macro "foot_cell" : tactic => `(tactic| (
  have hsp := headPart_9F y sp ram prg httbl hhh hhc
  have htile := fun k => headPart_tile y sp 4 ram prg (by decide) k
  have hk := fun i h => headPart_keeps y sp 4 ram prg (by decide) i h
  have hkce := hk 0xCE (by decide)
  have hk433 := hk 0x433 (by decide)
  have hk484 := hk 0x484 (by decide)
  have hk1d := hk 0x1D (by decide)
  have hk57 := hk 0x57 (by decide)
  have hk785 := hk 0x785 (by decide)
  have hk86 := hk 0x86 (by decide)
  have hk6d := hk 0x6D (by decide)
  have hk490 := hk 0x490 (by decide)
  have hk709 := hk 0x709 (by decide)
  have hk70e := hk 0x70E (by decide)
  have hk6db := hk 0x6DB (by decide)
  have hk786 := hk 0x786 (by decide)
  have hk45 := hk 0x45 (by decide)
  have hkb := hk 0xB (by decide)
  clear hk
  obtain ⟨h0, h1, h2, h3⟩ := htbl
  simp only [springLand, footStop, springHold, footCoin, footAxeAt, pipeEntryAt, impeded, lands, footSolid,
    footProbed, footTile, footTileL, footTileR, headSpeed, headBumps, headBlocked, headProbed, headTile, coinTile,
    solidTile, climbable, climbExt, bbOffset, bne] at hfc hfa hpe hsl hsp ⊢
  simp only [footCheck_ram, footCheck_pc, chkFoot_pc, footCheck_c0, footCheck_c1, footCheck_c2, footCheck_c3, footCheck_c4, footCheck_c5, footCheck_c6, footCheck_c7, footCheck_c8, footCheck_c9, footCheck_c10, footCheck_c11, footCheck_c12, footCheck_c13, footCheck_c14, chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6, chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15, chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23, chkFoot_c24]
  sym_exec [hkce, hk433, hk484, hk1d, hk57, hk785, hk86, hk6d, hk490, hk709, hk70e, hk6db, hk786, hk45, hkb, hsp,
    htile, footAxe, footGround, climbable, climbExt, pipeDown, impedeRam, impedeInto, bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })))

include htbl httbl hhc hhh hfc hfa hpe hsl

theorem foot_1D : footCheck_ram y sp ram prg 0x1D =
    bif lands prg ram y || springHold prg ram y then 0 else ram 0x1D := by foot_cell

theorem foot_CE : footCheck_ram y sp ram prg 0xCE = bif lands prg ram y then ram 0xCE &&& 0xF0 else ram 0xCE := by
  foot_cell
theorem foot_9F : footCheck_ram y sp ram prg 0x9F = bif lands prg ram y then 0 else headSpeed prg ram y := by
  foot_cell
theorem foot_433 : footCheck_ram y sp ram prg 0x433 = bif lands prg ram y then 0 else ram 0x433 := by foot_cell
theorem foot_484 : footCheck_ram y sp ram prg 0x484 = bif lands prg ram y then 0 else ram 0x484 := by foot_cell
theorem foot_490 : footCheck_ram y sp ram prg 0x490 =
    bif impeded prg ram y then impedeRam (ram 0x45) ram 0x490 else ram 0x490 := by foot_cell
theorem foot_57 : footCheck_ram y sp ram prg 0x57 =
    bif impeded prg ram y then impedeRam (ram 0x45) ram 0x57 else ram 0x57 := by foot_cell
theorem foot_785 : footCheck_ram y sp ram prg 0x785 =
    bif impeded prg ram y then impedeRam (ram 0x45) ram 0x785 else ram 0x785 := by foot_cell
theorem foot_86 : footCheck_ram y sp ram prg 0x86 =
    bif impeded prg ram y then impedeRam (ram 0x45) ram 0x86 else ram 0x86 := by foot_cell
theorem foot_6D : footCheck_ram y sp ram prg 0x6D =
    bif impeded prg ram y then impedeRam (ram 0x45) ram 0x6D else ram 0x6D := by foot_cell
theorem foot_709 : footCheck_ram y sp ram prg 0x709 = ram 0x709 := by foot_cell
theorem foot_70E : footCheck_ram y sp ram prg 0x70E = ram 0x70E := by foot_cell
theorem foot_6DB : footCheck_ram y sp ram prg 0x6DB = ram 0x6DB := by foot_cell
theorem foot_786 : footCheck_ram y sp ram prg 0x786 = ram 0x786 := by foot_cell
/-- Where the foot check ends: `ImpedePlayerMove`'s `rts` exactly when `impeded`, else the side check. -/
theorem foot_pc : footCheck_pc y sp ram prg = footPc prg ram y := by
  simp only [footPc]; foot_cell

end
end Smb.Sim.Bgc


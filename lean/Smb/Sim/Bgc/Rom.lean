import Smb.Sim.Leaf
import Smb.Sim.Bgc.Foot

/-!
# `PlayerBGCollision`'s path predicates with the cartridge ROM, and where its probes read

**The ROM argument.** Every predicate and summary of `Smb.Routine.PlayerBG` takes the program function `prg` and
reads it only as `prg (a &&& $7FFF)`. At a `Stage` the machine's `prg` is fixed by `At.code : Code romB` only in
that form (`prgEq_of_code`). `PrgEq prg prg'` (equal on every masked read) makes each predicate equal
(`*_prg`), so the path condition can be stated with the cartridge `romB`.

**Where the probes read** (`bbAddr`: `$0500 + lo + row`, lo ≤ `$DF`, row = ((`$CE` + Y adder) & `$F0`) − `$20`).
`probe_range`: when the height plus the adder is in `[$20, $F0)`, the address is in `$0500–$069F`. With the
cartridge's adders (`rom_adders`) this holds on the covered paths (`$CE < $CF`, `$DC95`):

* head (`head_range`): run only if `headProbed` (`$CE ≥ PlayerBGUpperExtent[size + crouch]`, `$20`/`$10`/`$AD`);
  adder `$04` big, `$02` big swimming, `$12` small or crouching; needs `PlayerSize ($754) ≤ 1`.
* feet (`foot_range`): adder `$20` for both feet.
* sides (`side_range`): upper probes (3, 5) run only at `$20 ≤ $CE`, lower ones (4, 6) only at `$08 ≤ $CE`;
  adders `$08`/`$18`.

So every block-buffer read of the covered paths is inside `$0500–$069F` ⊂ `Mcell`.
-/
namespace Smb.Sim.Bgc
open Smb.Routine

/-- Two program functions agree on every masked read (all the routine's ROM reads are masked). -/
def PrgEq (prg prg' : UInt16 → UInt8) : Prop := ∀ a : UInt16, prg (a &&& 0x7FFF) = prg' (a &&& 0x7FFF)

theorem romOf_mask (P : ByteArray) (a : UInt16) :
    Smb.Abs.romOf P (a ||| 0x8000) = Smb.Abs.romOf P (a &&& 0x7FFF) := by
  simp only [Smb.Abs.romOf]
  rw [show (a ||| 0x8000) &&& 0x7FFF = (a &&& 0x7FFF) &&& 0x7FFF by bv_decide]

/-- At a `Stage` (`At.code`) the machine's ROM reads are the cartridge's. -/
theorem prgEq_of_code {p : Smb.Plain} (h : Smb.Abs.Code romB p) : PrgEq p.prg romB := by
  intro a
  have e : (a ||| 0x8000) &&& 0x7FFF = a &&& 0x7FFF := by bv_decide
  have h1 := h (a ||| 0x8000) (by bv_decide)
  rw [e] at h1
  rw [h1]
  exact romOf_mask Smb.prg a

/-! ## Congruence in the ROM -/

section prg
variable {prg prg' : UInt16 → UInt8} (h : PrgEq prg prg') (ram : UInt16 → UInt8)
include h

theorem bbXAdd_prg (k : UInt8) : bbXAdd prg k = bbXAdd prg' k := h _
theorem bbYAdd_prg (k : UInt8) : bbYAdd prg k = bbYAdd prg' k := h _
theorem bbOffset_prg (y : UInt8) : bbOffset prg y = bbOffset prg' y := h _
theorem headProbed_prg : headProbed prg ram = headProbed prg' ram := by simp only [headProbed, h _]
theorem bbTile_prg (x k : UInt8) : bbTile prg ram x k = bbTile prg' ram x k := by
  simp only [bbTile, bbAddr, bbLo, bbRow, bbColumn, bbXSum, bbXAdd_prg h, bbYAdd_prg h]

/-- Every predicate below unfolds to `bbTile`, `bbOffset`, `headProbed` and RAM. -/
local macro "prg_cong" : tactic => `(tactic| (
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, headTile, footCoin, footAxeAt, pipeEntryAt,
    lands, impeded, footSolid, footProbed, footTile, footTileL, footTileR, springLand, springHold, footStop,
    noSideCoin, noSideClimb, noSidePipeEntry, sideTile, sideBlocks, sideOf, sideHitProbe,
    bbTile_prg h, bbOffset_prg h, headProbed_prg h]
  try rfl))

variable (y : UInt8)
theorem headCoin_prg : headCoin prg ram y = headCoin prg' ram y := by prg_cong
theorem headHit_prg : headHit prg ram y = headHit prg' ram y := by prg_cong
theorem headSpeed_prg : headSpeed prg ram y = headSpeed prg' ram y := by prg_cong
theorem footCoin_prg : footCoin prg ram y = footCoin prg' ram y := by prg_cong
theorem footAxeAt_prg : footAxeAt prg ram y = footAxeAt prg' ram y := by prg_cong
theorem pipeEntryAt_prg : pipeEntryAt prg ram y = pipeEntryAt prg' ram y := by prg_cong
theorem lands_prg : lands prg ram y = lands prg' ram y := by prg_cong
theorem impeded_prg : impeded prg ram y = impeded prg' ram y := by prg_cong
theorem springLand_prg : springLand prg ram y = springLand prg' ram y := by prg_cong
theorem springHold_prg : springHold prg ram y = springHold prg' ram y := by prg_cong
theorem noSideCoin_prg : noSideCoin prg ram = noSideCoin prg' ram := by prg_cong
theorem noSideClimb_prg : noSideClimb prg ram = noSideClimb prg' ram := by prg_cong
theorem noSidePipeEntry_prg : noSidePipeEntry prg ram = noSidePipeEntry prg' ram := by prg_cong
theorem sideBlocks_prg : sideBlocks prg ram = sideBlocks prg' ram := by prg_cong
theorem sideOf_prg : sideOf prg ram = sideOf prg' ram := by prg_cong
end prg

/-! ## The probe addresses -/

theorem bbYPos0 (ram : UInt16 → UInt8) : bbYPos ram 0 = ram 0xCE := rfl

/-- A probe reads inside `$0500–$069F` when height plus adder is in `[$20, $F0)`. -/
theorem probe_range (prg ram : UInt16 → UInt8) (k : UInt8)
    (h1 : 0x20 ≤ ram 0xCE + bbYAdd prg k) (h2 : ram 0xCE + bbYAdd prg k < 0xF0) :
    0x500 ≤ bbAddr prg ram 0 k &&& 0x7FF ∧ bbAddr prg ram 0 k &&& 0x7FF ≤ 0x69F := by
  simp only [bbAddr, bbLo, bbRow, bbYPos0]
  generalize bbColumn prg ram 0 k = c
  generalize ram 0xCE + bbYAdd prg k = s at *
  bv_decide

theorem y3 {y : UInt8} (hy : y < 3) : y = 0 ∨ y = 1 ∨ y = 2 := by bv_decide

/-- The cartridge's `PlayerBGUpperExtent` (read at `$DC62 + X`). -/
theorem rom_upper (X : UInt8) (hX : X ≤ 2) :
    romB ((0xDC62 + X.toUInt16) &&& 0x7FFF) = bif X == 0 then 0x20 else bif X == 1 then 0x10 else 0xAD := by
  rcases (show X = 0 ∨ X = 1 ∨ X = 2 by bv_decide) with rfl | rfl | rfl <;> native_decide

/-- The cartridge's head adder for box `y` (`BlockBufferAdderData`, `BlockBuffer_Y_Adder`). -/
theorem rom_head (y : UInt8) (hy : y < 3) :
    bbYAdd romB (bbOffset romB y) = bif y == 0 then 4 else bif y == 1 then 2 else 0x12 := by
  rcases y3 hy with rfl | rfl | rfl <;> native_decide

/-- The foot adders: `$20` for both feet and every box. -/
theorem rom_foot (y : UInt8) (hy : y < 3) (j : UInt8) (hj : j = 1 ∨ j = 2) :
    bbYAdd romB (bbOffset romB y + j) = 0x20 := by
  rcases y3 hy with rfl | rfl | rfl <;> rcases hj with rfl | rfl <;> native_decide

/-- The side adders: `$08` upper and `$18` lower for the big boxes, `$18` for the small/crouching box. -/
theorem rom_side (y : UInt8) (hy : y < 3) (k : UInt8) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) :
    bbYAdd romB (bbOffset romB y + k) = bif y == 2 || k == 4 || k == 6 then 0x18 else 0x08 := by
  rcases y3 hy with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> native_decide

/-- Both foot probes. -/
theorem foot_range (ram : UInt16 → UInt8) {y : UInt8} (hy : y < 3) (hce : ram 0xCE < 0xCF)
    {j : UInt8} (hj : j = 1 ∨ j = 2) :
    0x500 ≤ bbAddr romB ram 0 (bbOffset romB y + j) &&& 0x7FF ∧
      bbAddr romB ram 0 (bbOffset romB y + j) &&& 0x7FF ≤ 0x69F := by
  apply probe_range <;> rw [rom_foot y hy j hj] <;> (revert hce; generalize ram 0xCE = c; intro; bv_decide)

/-- `ChkCollSize`: the box index for the size, crouch and swimming. -/
def sizeIdx (ram : UInt16 → UInt8) : UInt8 :=
  bif ram 0x714 != 0 || ram 0x754 != 0 then 2 else bif ram 0x704 != 0 then 1 else 0

theorem sizeIdx_lt (ram : UInt16 → UInt8) : sizeIdx ram < 3 := by simp only [sizeIdx, bne]; bv_decide

theorem upperX_le (ram : UInt16 → UInt8) (h754 : ram 0x754 ≤ 1) :
    ram 0x754 + (bif ram 0x714 == 0 then 0 else 1) ≤ 2 := by
  revert h754; generalize ram 0x754 = a; generalize ram 0x714 = b; intro; bv_decide

/-- The head-probe arithmetic, on bytes (`a` = `$754`, `b` = `$714`, `d` = `$704`, `c` = `$CE`). -/
theorem headPure (c a b d t u : UInt8) (h754 : a ≤ 1) (hce : c < 0xCF)
    (hX : t = bif (a + bif b == 0 then 0 else 1) == 0 then 0x20 else
      bif (a + bif b == 0 then 0 else 1) == 1 then 0x10 else 0xAD)
    (hY : u = bif (bif b != 0 || a != 0 then (2 : UInt8) else bif d != 0 then 1 else 0) == 0 then 4 else
      bif (bif b != 0 || a != 0 then (2 : UInt8) else bif d != 0 then 1 else 0) == 1 then 2 else 0x12)
    (hp : t ≤ c) : 0x20 ≤ c + u ∧ c + u < 0xF0 := by
  subst hX hY; simp only [bne]; bv_decide

/-- The head probe, when it runs (`headProbed`); `PlayerSize ≤ 1`. (The cartridge facts enter as equations:
`bv_decide` must not see a hypothesis mentioning `romB`, or the kernel evaluates it.) -/
theorem head_range (ram : UInt16 → UInt8) (h754 : ram 0x754 ≤ 1) (hce : ram 0xCE < 0xCF)
    (hp : headProbed romB ram = true) :
    0x500 ≤ bbAddr romB ram 0 (bbOffset romB (sizeIdx ram)) &&& 0x7FF ∧
      bbAddr romB ram 0 (bbOffset romB (sizeIdx ram)) &&& 0x7FF ≤ 0x69F := by
  simp only [headProbed, decide_eq_true_eq] at hp
  have h := headPure _ _ _ (ram 0x704) _ _ h754 hce (rom_upper _ (upperX_le ram h754))
    (rom_head _ (sizeIdx_lt ram)) hp
  exact probe_range _ _ _ h.1 h.2

/-- The side-probe arithmetic, on bytes. -/
theorem sidePure (c y k u : UInt8) (hy : y < 3) (hce : c < 0xCF)
    (hk : (k = 3 ∨ k = 5) ∧ 0x20 ≤ c ∨ (k = 4 ∨ k = 6) ∧ 8 ≤ c)
    (hu : u = bif y == 2 || k == 4 || k == 6 then 0x18 else 0x08) : 0x20 ≤ c + u ∧ c + u < 0xF0 := by
  subst hu; bv_decide

theorem side_k (k c : UInt8) (hk : (k = 3 ∨ k = 5) ∧ 0x20 ≤ c ∨ (k = 4 ∨ k = 6) ∧ 8 ≤ c) :
    k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  rcases hk with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> simp [h]

/-- A side probe `k` (3, 5 upper; 4, 6 lower), when it runs. -/
theorem side_range (ram : UInt16 → UInt8) {y : UInt8} (hy : y < 3) (heb : ram 0xEB = bbOffset romB y)
    (hce : ram 0xCE < 0xCF) {k : UInt8}
    (hk : (k = 3 ∨ k = 5) ∧ 0x20 ≤ ram 0xCE ∨ (k = 4 ∨ k = 6) ∧ 8 ≤ ram 0xCE) :
    0x500 ≤ bbAddr romB ram 0 (ram 0xEB + k) &&& 0x7FF ∧ bbAddr romB ram 0 (ram 0xEB + k) &&& 0x7FF ≤ 0x69F := by
  rw [heb]
  have h := sidePure _ _ _ _ hy hce hk (rom_side y hy k (side_k k _ hk))
  exact probe_range _ _ _ h.1 h.2

end Smb.Sim.Bgc

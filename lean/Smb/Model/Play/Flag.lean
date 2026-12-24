import Smb.Model.Play.Bgc
import Smb.Model.Play.GameTimer

/-!
# `FlagpoleRoutine` (`$B855`, called at `$AF32`) on the RAM

The routine (`ldx #5; stx $08`, then slot 5):

* no flag (`$1B` ≠ `$30`): leaves at `ExitFlagP` (`$B8B5`); writes `$08` := 5 only;
* the flag, not sliding (`$0E` ≠ 4 or `$1D` ≠ 3): `$08` := 5, then the graphics tail `FPGfx` (`$B8AC`);
* sliding, not done (`$D4` < `$AA` and `$CE` < `$A2`): the step, then `FPGfx`. Carry is clear after the two
  compares, so `$41C` := `$41C` - 1 (carry out: `$41C` ≠ 0), `$D4` := `$D4` + 1 + that carry,
  `$10E` := `$10E` + 1 (`sec; sbc #$FF`, carry out: old `$10E` = `$FF`), `$10D` := `$10D` - 1 - (old `$10E` ≠ `$FF`).
  Exact for any `$41C`, `$10E`, `$10D` (the flag's load does not write `$41C` or `$10E`);
* sliding, done: `GiveFPScr` (`$B899`): `Y` := `$10F`; `$134 + $B850[Y]` := `$B84B[Y]`; `AddToScore` (`$BC27`):
  `DigitsMathRoutine` (`$8F5F`) with `Y` := `$BBFA[$753]` (one-player: `$0B`, the digits `$7DD`-`$7E2`), the
  status-bar record (`$8F06`, W6, the VRAM buffer: outside this function) and the leading-zero blank
  (`$2FB + [$300]`, buffer); then `$0E` := 5 and `FPGfx`.

`FPGfx` (`GetEnemyOffscreenBits` `$F1AF`, `RelativeEnemyPosition` `$F152`, `FlagpoleGfxHandler` `$E54B`) writes
scratch, `$3B9`/`$3AE`-style relative positions, offscreen bits and the sprite page: safety only, not modelled.

`flagApply` is ROM-exact on every cell it names (`flagW`, both players' digits), for any RAM. `flagOk` is the path
condition the `Plain` theorem will take: one-player (`$753` = 0, so the digits are `$7DD`-`$7E2`) and, on the
score path, `$10F` ≤ 4 (a larger index makes `$134 + X` reach the stack: agent97).
-/
namespace Smb.Model.Play

/-- `ram[a] := v`. -/
def setR (r : Ram) (a : UInt16) (v : UInt8) : Ram := fun i => if i = a then v else r i

/-- The flag is in slot 5. -/
def flagHere (r : Ram) : Bool := r 0x1B == 0x30

/-- The slide runs this frame (`FlagPost.sliding`). -/
def flagSliding (r : Ram) : Bool := flagHere r && r 0x0E == 4 && r 0x1D == 3

/-- The slide is over (`FlagPost.slideDone`). -/
def flagDone (r : Ram) : Bool := decide (0xAA ≤ r 0xD4) || decide (0xA2 ≤ r 0xCE)

/-- One slide step (`$B871`-`$B893`). -/
def flagStep (r : Ram) : Ram := fun i =>
  if i = 0x41C then r 0x41C - 1
  else if i = 0xD4 then r 0xD4 + 1 + (if r 0x41C ≠ 0 then 1 else 0)
  else if i = 0x10E then r 0x10E + 1
  else if i = 0x10D then r 0x10D - 1 - (if r 0x10E ≠ 0xFF then 1 else 0)
  else r i

/-- One pass of `DigitsMathRoutine`'s loop at `X = x`, `Y = y` (`dmDig`; the carry/borrow goes to `$133 + x`). -/
def dmPass (q : Ram) (x y : UInt8) : Ram :=
  let p := dmDig (q (0x134 + x.toUInt16)) (q (0x7D7 + y.toUInt16))
  fun i => if i = 0x7D7 + y.toUInt16 then p.1 else if i = 0x133 + x.toUInt16 then q i + p.2 else q i

/-- `DigitsMathRoutine` (`$8F5F`) with `Y = y`: the add loop (`X` = 5 down to 0) unless `OperMode` `$770` = 0,
then `$133`-`$139` := 0. -/
def digitsMath (q : Ram) (y : UInt8) : Ram :=
  let q' := if q 0x770 = 0 then q else
    dmPass (dmPass (dmPass (dmPass (dmPass (dmPass q 5 y) 4 (y - 1)) 3 (y - 2)) 2 (y - 3)) 1 (y - 4)) 0 (y - 5)
  fun i => if 0x133 ≤ i ∧ i ≤ 0x139 then 0 else q' i

/-- `GiveFPScr` (`$B899`) on RAM, up to `$0E` := 5 (the VRAM-buffer writes of `AddToScore` left out). -/
def flagScore (r : Ram) : Ram :=
  let y := r 0x10F
  let q := setR r (0x134 + (cart (0xB850 + y.toUInt16)).toUInt16) (cart (0xB84B + y.toUInt16))
  setR (digitsMath q (cart (0xBBFA + (r 0x753).toUInt16))) 0x0E 5

/-- **`FlagpoleRoutine` on RAM** (the graphics tail and the VRAM buffer left out). -/
def flagApply (r : Ram) : Ram :=
  let r8 := setR r 0x08 5
  if flagSliding r = true then (if flagDone r = true then flagScore r8 else flagStep r8) else r8

/-- The cells `flagApply` can change (one player: `$753` = 0). -/
def flagW : List UInt16 :=
  [0x08, 0x0E, 0xD4, 0x41C, 0x10D, 0x10E, 0x133, 0x134, 0x135, 0x136, 0x137, 0x138, 0x139,
   0x7DD, 0x7DE, 0x7DF, 0x7E0, 0x7E1, 0x7E2]

/-- **The path condition**: one player, and the score index in the tables' range on the score path. -/
def flagOk (r : Ram) : Bool :=
  r 0x753 == 0 && (!(flagSliding r && flagDone r) || decide (r 0x10F ≤ 4))

/-- The tables `GiveFPScr` and `AddToScore` read, on the covered range: the digit modifier index is 3 or 4
(`$137`/`$138`), the digit 5, 2, 8, 4, 1 (×100: 5000, 2000, 800, 400, 100), player 1's digit offset `$0B`. -/
theorem flag_tables : cart 0xBBFA = 0x0B ∧
    ([0, 1, 2, 3, 4] : List UInt8).map (fun y => cart (0xB850 + y.toUInt16)) = [3, 3, 4, 4, 4] ∧
    ([0, 1, 2, 3, 4] : List UInt8).map (fun y => cart (0xB84B + y.toUInt16)) = [5, 2, 8, 4, 1] := by
  native_decide

end Smb.Model.Play

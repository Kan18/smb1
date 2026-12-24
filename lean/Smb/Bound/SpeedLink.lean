import Smb.Model.Play.Ram
import Std.Tactic.BVDecide

/-!
# One run of the horizontal system never advances the measure by more than 640

This file proves `hstep_ok`, over an abstract one-run relation `HStep` on the horizontal cells.

## The cells (`HC`, read from a `Ram` by `hc`)

`$6D:$86` Mario's page:pixel `P`, `$0400` his sub-pixel, `$071A:$071C` the screen's left edge `L`,
`$071B:$071D` its right edge `R`, `$03A1` `Platform_X_Scroll`, `$57` `Player_X_Speed`, `$06FF`
`Player_X_Scroll`, `$0755` `Player_Pos_ForScroll`, `$0785` `SideCollisionTimer`, `$09` `FrameCounter`.
`D = P − L` (mod 2^16).

## The measure

`phi`: `256·P + $0400` if `D < $8000`, else `256·L`.

## The invariant `J`

- J0 `speedOk $57`, `R = L + 255`, `$03A1 = 0`, and `$06FF ∈ −3..3`.
  The C check takes the stale `$06FF` of a noMove run in
  −3..3 as a fact (its loop `q = -3..3`, line 75). Here it has to be carried, because noMove runs
  scroll on it.
- J1 `onScr D`: `D ≤ $F0 ∨ D = $FFFF`.
- J2 `$09` even → `$0755 = low8 D`. This is the C check's `ps = 0` clause, with `ps` read from the
  `$09` parity.
- J3 is the C check's `ps = 1` clause, in a closed form. With `k = low8 D − $0755 + 4`:
  - `k ≤ 7`;
  - `e = D + 4 − k` is `onScr`;
  - `e = $FFFF → $0785 ≥ 2`.
  `J3_iff` shows it equal to §5's `∃ e` form.
- J4 `D = $FFFF → $0785 ≥ 3`.

## The relation `HStep`

`HStep r r'`: there are a kind `k` and choices such that the cells of `r'` are `stepC (hc r) …`.
The choices are:
- `sp`, the speed after the physics, with `speedOk`;
- `tdec`, the timers running;
- `lock`, `ScrollLock`;
- `zs`, whether the clamp zeroes the speed (`Left_Right_Buttons` free);
- `imp`, the impede side: 0 none, 1, 2;
- `skip`, the blink skip, allowed only if `$09` is even (`hsk`).

Clause by clause:
- `Kind.freeze`: power-up or injury freeze, no `PlayerCtrlRoutine`. All cells stay except `$0755`
  (written or skipped) and `$09 + 1`. **`$0785` does not tick.** Freezes have `$0747 ∉ {0, 1}`; `J` fails without this.
- `t1`: `$0785 − 1` if `tdec` and `$0785 ≠ 0`.
- `Kind.move`: `MovePlayerHorizontally` exactly:
  - `lo = sp <<< 4`, `hi` the sign-extended high nibble;
  - sub-pixel `f = $0400 + lo`, carry `c`;
  - `P1 = P + sext hi + c`;
  - `$06FF := c + hi`.
  The carry `c` is exact.
- `Kind.noMove`: `P`, `$0400` and `$06FF` stay. The speed after the physics is `sp`, as for a move.
- The scroll:
  - `q = $06FF + $03A1`;
  - it scrolls iff `¬lock ∧ $0755 ≥ $50 ∧ t1 = 0 ∧ q ∈ 1..$7F`;
  - `y = q`, or `q − 1` when `q ≥ 2 ∧ $0755 < $70`;
  - `L1 = L + y`, `R1 = L1 + 255` if it scrolls, else `R`.
- The clamp, in `scrollRam_spec`'s ROM form (ScrollDefs):
  - left if `R1 − P1 ≥ $8000`, or `$38 ≤ R1 − P1 ∧ L1 − P1 < $8000`: `P := L1`;
  - right if `R1 − P1 < $10`: `P := R1 − $10`;
  - the speed is zeroed if `zs`.
  It can be written in the `D` form (`D1 == 0 || D1 >= 0x100` / `D1 >= 0xF0`). The two agree
  under J0.
- `ImpedePlayerMove`:
  - side 1 if speed < $80: `P − 1`;
  - side 2 if `speed − 1 ≥ $80`: `P + 1`;
  - either way `$0785 := $10` and speed 0.
- `$0755 := low8 (P3 − L1)` (`RenderPlayerSub` through `$03AD`), or kept if `skip`. Then
  `$03A1 := 0` and `$09 + 1`.

## Results

`hstep_ok`: `J r → HStep r r' → phi r' ≤ phi r + 640 ∧ J r'`, given **`leftL r < $FF00`** (also
new against §5). The measure is a `Nat` over 16-bit pages; at page `$FF` a 1-pixel left move of
Mario wraps `P` to `$FFFF`. This is the no-overflow assumption; 1-1's pages are ≤ `$0D`.

`hstep_kind`: the bounds per kind are 640 (move), 511 (noMove) and **0 (freeze)**.

The bounds are tight. With 639 or 510, `bv_decide` finds a counterexample:
- move: speed 40;
- noMove: D = `$FFFF`, sub-pixel `$FF`, side-2 impede.
Both additions to §5 are needed:
- without `leftL < $FF00`, there is a counterexample at L = `$FFFD`;
- without J0's `$06FF` clause, a noMove run scrolls on a stale `$3F`.
These were checked by editing the file and rebuilding, then restoring it.

`J_tas1047`: `J` holds at the TAS's RAM after frame 1047 (emu/replay `--tas-startup`, `DUMP`). Its
cells: `P = $0A38`, `$0400 = $10`, `L = $0A00`, `R = $0AFF`, `$57 = 1`, `$06FF = 0`,
`$0755 = $38`, `$0785 = 0`, `$09 = $79`.

Build: `scripts/lean.sh lake build Smb.Bound.SpeedLink`.
-/
namespace Smb.Bound.SpeedLink
open Smb.Model.Play

/-- The horizontal cells. -/
structure HC where
  pg : UInt8      -- $6D
  px : UInt8      -- $86
  sub : UInt8     -- $0400
  lp : UInt8      -- $071A
  lx : UInt8      -- $071C
  rp : UInt8      -- $071B
  rx : UInt8      -- $071D
  plat : UInt8    -- $03A1
  spd : UInt8     -- $57
  xs : UInt8      -- $06FF
  p755 : UInt8    -- $0755
  t785 : UInt8    -- $0785
  fc : UInt8      -- $09
  deriving DecidableEq

def hc (r : Ram) : HC :=
  ⟨r 0x6D, r 0x86, r 0x400, r 0x71A, r 0x71C, r 0x71B, r 0x71D, r 0x3A1, r 0x57, r 0x6FF, r 0x755,
   r 0x785, r 0x09⟩

def pos16 (p x : UInt8) : UInt16 := p.toUInt16 <<< 8 ||| x.toUInt16

namespace HC
def P (a : HC) : UInt16 := pos16 a.pg a.px
def L (a : HC) : UInt16 := pos16 a.lp a.lx
def R (a : HC) : UInt16 := pos16 a.rp a.rx
def D (a : HC) : UInt16 := a.P - a.L
end HC

def speedOk (v : UInt8) : Bool := v ≤ 0x28 || 0xD8 ≤ v
def onScr (d : UInt16) : Bool := d ≤ 0xF0 || d == 0xFFFF

/-- The measure in 1/256 pixel, as a 32-bit word (it is below 2^24). -/
def phi32 (a : HC) : UInt32 :=
  if a.D < 0x8000 then a.P.toUInt32 <<< 8 ||| a.sub.toUInt32 else a.L.toUInt32 <<< 8

/-- J3's closed form: the `D'` of the C check's `ps = 1` clause is `e = D + 4 − k`. -/
def j3 (a : HC) : Bool :=
  let k := a.D.toUInt8 - a.p755 + 4
  let e := a.D + 4 - k.toUInt16
  k ≤ 7 && onScr e && (!(e == 0xFFFF) || 2 ≤ a.t785)

def jc (a : HC) : Bool :=
  speedOk a.spd && a.R == a.L + 255 && a.plat == 0 && a.xs + 3 ≤ 6 &&
  onScr a.D &&
  (!(a.fc &&& 1 == 0) || a.p755 == a.D.toUInt8) &&
  j3 a &&
  (!(a.D == 0xFFFF) || 3 ≤ a.t785)

inductive Kind where
  | move | noMove | freeze
  deriving DecidableEq

/-- One run on the cells (the clauses are listed in the header). -/
def stepC (a : HC) (k : Kind) (sp : UInt8) (tdec lock zs : Bool) (imp : UInt8) (skip : Bool) : HC :=
  match k with
  | .freeze => { a with p755 := if skip then a.p755 else a.D.toUInt8, fc := a.fc + 1 }
  | k =>
    let t1 := if tdec && !(a.t785 == 0) then a.t785 - 1 else a.t785
    -- MovePlayerHorizontally (move) or nothing (noMove)
    let lo := sp <<< 4
    let hi := if sp >>> 4 < 8 then sp >>> 4 else (sp >>> 4) ||| 0xF0
    let f := a.sub.toUInt16 + lo.toUInt16
    let c := (f >>> 8).toUInt8
    let hx : UInt16 := if hi < 0x80 then hi.toUInt16 else hi.toUInt16 ||| 0xFF00
    let mv : Bool := match k with | .move => true | _ => false
    let P1 := if mv then a.P + hx + c.toUInt16 else a.P
    let sub1 := if mv then f.toUInt8 else a.sub
    let A := if mv then c + hi else a.xs
    -- ScrollHandler
    let q := A + a.plat
    let scr := !lock && 0x50 ≤ a.p755 && t1 == 0 && !(q == 0) && q < 0x80
    let y : UInt8 := if scr then (if a.p755 < 0x70 then (if 2 ≤ q then q - 1 else q) else q) else 0
    let L1 := a.L + y.toUInt16
    let R1 := if scr then L1 + 255 else a.R
    -- ChkPOffscr (scrollRam_spec)
    let clL := 0x8000 ≤ R1 - P1 || (0x38 ≤ R1 - P1 && L1 - P1 < 0x8000)
    let clR := !clL && R1 - P1 < 0x10
    let P2 := if clL then L1 else if clR then R1 - 0x10 else P1
    let sp2 := if (clL || clR) && zs then 0 else sp
    -- PlayerBGCollision: at most one ImpedePlayerMove
    let i1 := imp == 1 && sp2 < 0x80
    let i2 := imp == 2 && 0x80 ≤ sp2 - 1
    let P3 := if i1 then P2 - 1 else if i2 then P2 + 1 else P2
    let sp3 := if i1 || i2 then 0 else sp2
    let t2 := if i1 || i2 then 0x10 else t1
    -- RenderPlayerSub ($0755 := $03AD = $86 − $071C) or the blink skip
    { pg := (P3 >>> 8).toUInt8, px := P3.toUInt8, sub := sub1, lp := (L1 >>> 8).toUInt8, lx := L1.toUInt8,
      rp := (R1 >>> 8).toUInt8, rx := R1.toUInt8, plat := 0, spd := sp3, xs := q,
      p755 := if skip then a.p755 else (P3 - L1).toUInt8, t785 := t2, fc := a.fc + 1 }

def bound : Kind → UInt32
  | .move => 640
  | .noMove => 511
  | .freeze => 0

/-- The cell-level step theorem, one kind at a time. -/
theorem stepC_ok (a : HC) (k : Kind) (sp : UInt8) (tdec lock zs : Bool) (imp : UInt8) (skip : Bool)
    (hJ : jc a = true) (hs : speedOk sp = true) (hsk : skip = true → a.fc &&& 1 = 0)
    (hL : a.L < 0xFF00) :
    jc (stepC a k sp tdec lock zs imp skip) = true ∧
    phi32 (stepC a k sp tdec lock zs imp skip) ≤ phi32 a + bound k ∧ phi32 a ≤ 0xFFFFFF := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  cases k <;>
  simp only [stepC, jc, j3, phi32, bound, HC.P, HC.L, HC.R, HC.D, pos16, speedOk, onScr] at * <;>
  bv_decide (config := { enums := false })

/-! ## On `Ram` -/

def pixP (r : Ram) : UInt16 := (hc r).P
def leftL (r : Ram) : UInt16 := (hc r).L
def dX (r : Ram) : UInt16 := (hc r).D

/-- The measure (old `phi`). -/
def phi (r : Ram) : Nat := (phi32 (hc r)).toNat

/-- The invariant. -/
def J (r : Ram) : Prop := jc (hc r) = true

def HStepK (k : Kind) (r r' : Ram) : Prop :=
  ∃ (sp : UInt8) (tdec lock zs : Bool) (imp : UInt8) (skip : Bool),
    speedOk sp = true ∧ (skip = true → r 0x09 &&& 1 = 0) ∧ hc r' = stepC (hc r) k sp tdec lock zs imp skip

/-- One unpaused run of the horizontal system. -/
def HStep (r r' : Ram) : Prop := ∃ k, HStepK k r r'

theorem hstep_kind {k : Kind} {r r' : Ram} (hJ : J r) (hL : leftL r < 0xFF00) (h : HStepK k r r') :
    phi r' ≤ phi r + (bound k).toNat ∧ J r' := by
  obtain ⟨sp, tdec, lock, zs, imp, skip, hs, hsk, he⟩ := h
  have := stepC_ok (hc r) k sp tdec lock zs imp skip hJ hs hsk hL
  rw [← he] at this
  obtain ⟨hj, hle, hlt⟩ := this
  refine ⟨?_, hj⟩
  have hb : (bound k).toNat ≤ 640 := by cases k <;> decide
  have h1 : (phi32 (hc r) + bound k).toNat = (phi32 (hc r)).toNat + (bound k).toNat := by
    rw [UInt32.toNat_add]
    have : (phi32 (hc r)).toNat ≤ 0xFFFFFF := by
      rw [UInt32.le_iff_toNat_le] at hlt; simpa using hlt
    omega
  rw [UInt32.le_iff_toNat_le, h1] at hle
  exact hle

/-- **B2b-1.** -/
theorem hstep_ok {r r' : Ram} (hJ : J r) (hL : leftL r < 0xFF00) (h : HStep r r') :
    phi r' ≤ phi r + 640 ∧ J r' := by
  obtain ⟨k, hk⟩ := h
  have := hstep_kind hJ hL hk
  have hb : (bound k).toNat ≤ 640 := by cases k <;> decide
  exact ⟨by omega, this.2⟩

/-- A freeze leaves the measure where it is. -/
theorem hstep_freeze {r r' : Ram} (hJ : J r) (hL : leftL r < 0xFF00) (h : HStepK .freeze r r') :
    phi r' ≤ phi r ∧ J r' := by
  have := hstep_kind hJ hL h
  simpa [bound] using this

/-! ## J3 and §5's `∃ e` form -/

theorem j3_iff (a : HC) :
    j3 a = true ↔ ∃ e : UInt16, onScr e = true ∧ a.p755 = e.toUInt8 ∧ a.D - e + 4 ≤ 7 ∧
      (e = 0xFFFF → 2 ≤ a.t785) := by
  simp only [j3, onScr]
  generalize a.D = d
  generalize a.p755 = p
  generalize a.t785 = t
  constructor
  · intro h
    refine ⟨d + 4 - (d.toUInt8 - p + 4).toUInt16, by bv_decide (config := { enums := false }), by bv_decide (config := { enums := false }), by bv_decide (config := { enums := false }), ?_⟩
    have : d + 4 - (d.toUInt8 - p + 4).toUInt16 = 0xFFFF → 2 ≤ t := by bv_decide (config := { enums := false })
    exact this
  · rintro ⟨e, h1, h2, h3, h4⟩
    subst h2
    bv_decide (config := { enums := false })

/-! ## Satisfiability: the TAS at frame 1047 -/

def tas1047 : HC := ⟨0x0A, 0x38, 0x10, 0x0A, 0x00, 0x0A, 0xFF, 0, 1, 0, 0x38, 0, 0x79⟩

theorem J_tas1047 : jc tas1047 = true := by decide

end Smb.Bound.SpeedLink

#print axioms Smb.Bound.SpeedLink.hstep_ok
#print axioms Smb.Bound.SpeedLink.hstep_kind
#print axioms Smb.Bound.SpeedLink.j3_iff
#print axioms Smb.Bound.SpeedLink.J_tas1047

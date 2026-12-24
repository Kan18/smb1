import Smb.Bound.SpeedLink
import Smb.Model.Play.Air
import Smb.Model.Play.Ctrl
import Smb.Model.Play.Scroll
import Smb.Model.Play.Timers
import Smb.Model.Play.Pause
import Smb.Sim.Move

/-!
# B2b-2a: the concrete play functions on the horizontal cells

Effect on `hc` (`Smb.Bound.SpeedLink`) of every concrete `Smb.Model.Play` function on a play
run's path, and their composition in `playStep`'s order, as `stepC … .move … 0 true`. That is: no
impede, and `$0755` not yet written, because the opaque `bgc` and `gfx` come after.

## Imports

Only `Smb.Model.Play.*`, `Smb.Routine.ScrollDefs` (through `Scroll`) and `Smb.Sim.Move` (frame lemmas
of `jumpApply`, `xPhysApply` and `mphApply`). The `Sim` segment files that define `pauseSt`
(`PauseSeg`) and `msPreApply` (`MsPreSeg`) import the files under edit (`RunPlay`, `SpikeInv`).
The lemmas here are therefore stated over their bodies:
- `pauseApply`: `pauseSt` is `pauseApply` except at `$1FB`/`$1FC`;
- `physicsApply ∘ crouchApply`: this is `msPreApply` by `rfl`.

## Lemmas

- Frames (`hc` unchanged): `hc_set_joy`, `hc_pauseApply`, `hc_ctrlInApply`, `hc_crouchApply`,
  `hc_jumpApply`, `hc_xPhysApply`, `hc_physicsApply`, `hc_ctrl2Apply`, `hc_relApply`, `hc_holeApply`.
- Timers:
  - `hc_timers_paused`: paused, `hc` unchanged;
  - `hc_timers`: unpaused, `hc` becomes `tmC (hc r) (tdecOf r)`, i.e. `$0785 − 1` iff
    `tdecOf r = ($0747 ∈ {0, 1})` and `$0785 ≠ 0`, and `$09 + 1`;
  - `timers_785`, `timers_09`, `timers_keep`.
- Movement:
  - `hc_onGround`, `hc_air`, `hc_mvConc`: `hc` becomes `mvC (hc r) sp`. This is
    `movePlayerHorizontally 0 sp` on `$6D/$86/$400`, `$06FF := A`, `$57 = sp`, where `sp` is the speed
    the movement leaves (after `ImposeFriction`);
  - needs `$70E = 0`.
- Speed:
  - `caps_physics` (`X_Physics` leaves `MaximumRightSpeed ≤ $28`, `MaximumLeftSpeed ≥ $D8`,
    `FrictionAdderHigh ≤ 1`);
  - `fric_speedOk`, `anim_speed`;
  - `speedOk_onGround`, `speedOk_air`, `speedOk_mvConc`.
- Scroll: `hc_scroll`: `hc (scrollApply r) = scC (hc r) ($723) ($0C)`. It is proved from `scrollRam`
  through `GetXOffscreenBits`' `offBits`. `scrollRam_spec` is a docstring in ScrollDefs, not a theorem.
- Composition:
  - `scC_mvC_tmC`: timers, movement and scroll on the cells are `stepC a .move sp tdec lock zs 0 true`;
  - `play_concrete`: the same over the functions.

## Differences from `stepC` found

**The ROM scrolls for `$06FF + $03A1 ∈ 1..$80`; `stepC` (and the C check) for `1..$7F`.** They
differ only at `$80`. `scC_mvC_tmC` shows they agree under `speedOk sp` and `$03A1 = 0`: there the sum
is `A ∈ −3..3`.

Nothing else differs:
- the carry, the order (timers, movement, scroll, rel) and the clamp are as `stepC` has them;
- the left clamp's ROM form matches `stepC`'s;
- the speed zeroing is `stepC`'s `zs`, with `zs` the clamp's `Left_Right_Buttons` test.
-/
namespace Smb.Bound.SpeedPlay
open Smb.Model.Play Smb.Routine Smb.Sim Smb.Bound.SpeedLink

/-! ## Frame lemmas -/

/-- The cells `hc` reads. -/
def hcell (i : UInt16) : Prop :=
  i = 0x6D ∨ i = 0x86 ∨ i = 0x400 ∨ i = 0x71A ∨ i = 0x71C ∨ i = 0x71B ∨ i = 0x71D ∨ i = 0x3A1 ∨
  i = 0x57 ∨ i = 0x6FF ∨ i = 0x755 ∨ i = 0x785 ∨ i = 0x09

theorem hc_frame {f r : Ram} (h : ∀ i, hcell i → f i = r i) : hc f = hc r := by
  simp only [hc]
  rw [h 0x6D (by simp [hcell]), h 0x86 (by simp [hcell]), h 0x400 (by simp [hcell]),
    h 0x71A (by simp [hcell]), h 0x71C (by simp [hcell]), h 0x71B (by simp [hcell]),
    h 0x71D (by simp [hcell]), h 0x3A1 (by simp [hcell]), h 0x57 (by simp [hcell]),
    h 0x6FF (by simp [hcell]), h 0x755 (by simp [hcell]), h 0x785 (by simp [hcell]),
    h 0x09 (by simp [hcell])]

/-- Discharge `¬ (i = a ∨ …)` for each `hcell` address. -/
macro "hcell_tac" hi:ident : tactic =>
  `(tactic| (rcases $hi:ident with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide))

/-- `hc f = hc r` cell by cell, each by evaluation. -/
macro "hc_rfl" : tactic =>
  `(tactic| (apply hc_frame; intro i hi; rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> rfl))

theorem hc_set_joy (r : Ram) (j₁ j₂ : UInt8) : hc ((r.set 0x6FC j₁).set 0x6FD j₂) = hc r := by
  simp [hc, Ram.set]

theorem hc_pauseApply (r : Ram) : hc (pauseApply r) = hc r := by
  simp only [hc, pauseApply]
  cases pauseOn r <;> cases r 0x777 != 0 <;> cases r 0x6FC &&& 0x10 == 0 <;> cases r 0x776 &&& 0x80 != 0 <;> simp

theorem hc_ctrlInApply (r : Ram) : hc (ctrlInApply r) = hc r := by
  simp only [hc, ctrlInApply]; cases r 0x0E == 0x0B <;> simp

theorem hc_crouchApply (r : Ram) : hc (crouchApply r) = hc r := by hc_rfl

theorem hc_ctrl2Apply (r : Ram) : hc (ctrl2Apply r) = hc r := by hc_rfl

theorem hc_relApply (r : Ram) : hc (relApply r) = hc r := by hc_rfl

theorem hc_holeApply (r : Ram) : hc (holeApply r) = hc r := by hc_rfl

theorem hc_jumpApply (r : Ram) : hc (jumpApply r) = hc r :=
  hc_frame fun i hi => jumpApply_frame r i (by hcell_tac hi)

theorem hc_xPhysApply (r : Ram) : hc (xPhysApply r) = hc r :=
  hc_frame fun i hi => xPhysApply_frame r i (by hcell_tac hi)

theorem hc_physicsApply (r : Ram) : hc (physicsApply r) = hc r := by
  simp only [physicsApply, hc_xPhysApply, hc_jumpApply]

/-! ## Timers -/

/-- The timers run (`$0785` may tick): `TimerControl` 0, or 1 (it reaches 0 this run). -/
def tdecOf (r : Ram) : Bool := r 0x747 == 0 || r 0x747 == 1

/-- The timers on the cells: `$0785` down by 1 if `tdec` and not 0; `$09 + 1`. -/
def tmC (a : HC) (tdec : Bool) : HC :=
  { a with t785 := if tdec && !(a.t785 == 0) then a.t785 - 1 else a.t785, fc := a.fc + 1 }

theorem hc_timers_paused (r : Ram) (hp : r 0x776 &&& 1 ≠ 0) : hc (timersApply r) = hc r := by
  have hp' : (r 0x776 &&& 1 != 0) = true := by simpa using hp
  apply hc_frame; intro i hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp only [timersApply, hp'] <;> rfl

theorem timers_keep (r : Ram) (hnp : r 0x776 &&& 1 = 0) (i : UInt16) (hi : hcell i) (h1 : i ≠ 0x785)
    (h2 : i ≠ 0x09) : timersApply r i = r i := by
  have hnp' : (r 0x776 &&& 1 != 0) = false := by simp [hnp]
  unfold timersApply; rw [hnp', Bool.cond_false]
  cases hb : (r 0x747 != 0 && r 0x747 - 1 != 0)
  · rw [Bool.cond_false]
    cases ht : (r 0x77F - 1) &&& 0x80 != 0 <;>
    · rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
  · rw [Bool.cond_true]
    rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem timers_09 (r : Ram) (hnp : r 0x776 &&& 1 = 0) : timersApply r 0x09 = r 0x09 + 1 := by
  have hnp' : (r 0x776 &&& 1 != 0) = false := by simp [hnp]
  unfold timersApply; rw [hnp', Bool.cond_false]
  cases hb : (r 0x747 != 0 && r 0x747 - 1 != 0)
  · rw [Bool.cond_false]; rfl
  · rw [Bool.cond_true]; rfl

theorem rotApply_ne (X : Ram) (i : UInt16) (h1 : i ≠ 0x7A7) (h2 : i ≠ 0x7A8) (h3 : i ≠ 0x7A9)
    (h4 : i ≠ 0x7AA) (h5 : i ≠ 0x7AB) (h6 : i ≠ 0x7AC) (h7 : i ≠ 0x7AD) (h8 : i ≠ 0x00) : rotApply X i = X i := by
  simp only [rotApply, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3,
    beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
    beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h8, Bool.cond_false]

theorem inc09_ne (X : Ram) (i : UInt16) (h : i ≠ 0x09) : inc09 X i = X i := by
  simp only [inc09, beq_eq_false_iff_ne.mpr h, Bool.cond_false]

theorem timers_785 (r : Ram) (hnp : r 0x776 &&& 1 = 0) :
    timersApply r 0x785 = if tdecOf r && !(r 0x785 == 0) then r 0x785 - 1 else r 0x785 := by
  have hnp' : (r 0x776 &&& 1 != 0) = false := by simp [hnp]
  unfold timersApply; rw [hnp', Bool.cond_false]
  have ht : tdecOf r = !(r 0x747 != 0 && r 0x747 - 1 != 0) := by
    unfold tdecOf
    generalize r 0x747 = x
    simp only [bne]; bv_decide
  rw [ht]
  cases hb : (r 0x747 != 0 && r 0x747 - 1 != 0)
  · rw [Bool.cond_false]
    have e : rotApply (inc09 (tDecN (tTop r) (tCtrl r))) 0x785 = tDecN (tTop r) (tCtrl r) 0x785 := by
      rw [rotApply_ne _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), inc09_ne _ _ (by decide)]
    rw [e]
    have e2 : tCtrl r 0x785 = r 0x785 := by simp [tCtrl]
    have e3 : (0x785 ≤ 0x780 + (tTop r).toUInt16) = True := by
      unfold tTop; cases (r 0x77F - 1) &&& 0x80 != 0 <;> decide
    unfold tDecN
    rw [e2]
    cases h : r 0x785 == 0 <;> simp_all
  · rw [Bool.cond_true]
    have e : rotApply (inc09 (fun i => bif i == 0x747 then r 0x747 - 1 else r i)) 0x785 = r 0x785 := by
      rw [rotApply_ne _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), inc09_ne _ _ (by decide)]
      simp only [beq_eq_false_iff_ne.mpr (by decide : (0x785 : UInt16) ≠ 0x747), Bool.cond_false]
    rw [e]; simp

theorem hc_timers (r : Ram) (hnp : r 0x776 &&& 1 = 0) : hc (timersApply r) = tmC (hc r) (tdecOf r) := by
  have k := timers_keep r hnp
  simp only [hc, tmC]
  rw [timers_09 r hnp, timers_785 r hnp,
    k 0x6D (by simp [hcell]) (by decide) (by decide), k 0x86 (by simp [hcell]) (by decide) (by decide),
    k 0x400 (by simp [hcell]) (by decide) (by decide), k 0x71A (by simp [hcell]) (by decide) (by decide),
    k 0x71C (by simp [hcell]) (by decide) (by decide), k 0x71B (by simp [hcell]) (by decide) (by decide),
    k 0x71D (by simp [hcell]) (by decide) (by decide), k 0x3A1 (by simp [hcell]) (by decide) (by decide),
    k 0x57 (by simp [hcell]) (by decide) (by decide), k 0x6FF (by simp [hcell]) (by decide) (by decide),
    k 0x755 (by simp [hcell]) (by decide) (by decide)]
  rfl

/-! ## Movement -/

/-- `MovePlayerHorizontally` at speed `sp` (jumpspring 0), and `$06FF := A`, `$57 = sp`. -/
def mvC (a : HC) (sp : UInt8) : HC :=
  { a with pg := (movePlayerHorizontally 0 sp a.sub a.px a.pg).page,
           px := (movePlayerHorizontally 0 sp a.sub a.px a.pg).x,
           sub := (movePlayerHorizontally 0 sp a.sub a.px a.pg).mf, spd := sp,
           xs := (movePlayerHorizontally 0 sp a.sub a.px a.pg).a }

theorem mvC_spd (a : HC) (x sp : UInt8) : mvC { a with spd := x } sp = mvC a sp := rfl

theorem hc_spd {r r' : Ram} (h : ∀ i, hcell i → i ≠ 0x57 → r' i = r i) :
    hc r' = { hc r with spd := r' 0x57 } := by
  simp only [hc]
  rw [h 0x6D (by simp [hcell]) (by decide), h 0x86 (by simp [hcell]) (by decide),
    h 0x400 (by simp [hcell]) (by decide), h 0x71A (by simp [hcell]) (by decide),
    h 0x71C (by simp [hcell]) (by decide), h 0x71B (by simp [hcell]) (by decide),
    h 0x71D (by simp [hcell]) (by decide), h 0x3A1 (by simp [hcell]) (by decide),
    h 0x6FF (by simp [hcell]) (by decide), h 0x755 (by simp [hcell]) (by decide),
    h 0x785 (by simp [hcell]) (by decide), h 0x09 (by simp [hcell]) (by decide)]

theorem fric_frame (lr : UInt8) (r : Ram) (i : UInt16) (h1 : i ≠ 0x705) (h2 : i ≠ 0x57) (h3 : i ≠ 0x700) :
    fricApply lr r i = r i := by
  unfold fricApply; simp only [Ram.set, h1, h2, h3, ite_false]

theorem fric_57 (lr : UInt8) (r : Ram) : fricApply lr r 0x57 = (fricOf lr r).speed := by
  unfold fricApply; simp [Ram.set]

theorem anim_frame (r : Ram) (i : UInt16) (h1 : i ≠ 0x70C) (h2 : i ≠ 0x703) (h3 : i ≠ 0x57) (h4 : i ≠ 0x705)
    (h5 : i ≠ 0x45) : animApply r i = r i := by
  unfold animApply; simp only [Ram.set, h1, h2, h3, h4, h5, ite_false]

theorem anim_57 (r : Ram) : animApply r 0x57 = (animOf r).speed := by
  unfold animApply; simp [Ram.set]

theorem grav_frame (r : Ram) (i : UInt16) (h1 : i ≠ 0x416) (h2 : i ≠ 0xCE) (h3 : i ≠ 0xB5) (h4 : i ≠ 0x433)
    (h5 : i ≠ 0x9F) : gravApply r i = r i := by
  simp only [gravApply, Ram.set, h1, h2, h3, h4, h5, ite_false]

/-- `MovePlayerHorizontally` and `$06FF := A` on the cells. -/
theorem hc_mph_set (r : Ram) (h : r 0x70E = 0) :
    hc ((mphApply r).set 0x6FF (mphOf r).a) = mvC (hc r) (r 0x57) := by
  unfold mphApply
  simp only [hc, mvC, mphOf, h, Ram.set]
  rfl

/-- The ground run's cells: as `mvC` at the speed it leaves. -/
theorem hc_onGround (r : Ram) (h : r 0x70E = 0) :
    hc (onGroundApply r) = mvC (hc r) (onGroundApply r 0x57) := by
  let r2 := if r 0x0C = 0 then animApply r else (animApply r).set 0x33 (r 0x0C)
  let r3 := fricApply (r 0x0C) r2
  have e : onGroundApply r = (mphApply r3).set 0x6FF (mphOf r3).a := by unfold onGroundApply; rfl
  have k2 : ∀ i, i ≠ 0x57 → i ≠ 0x70C → i ≠ 0x703 → i ≠ 0x705 → i ≠ 0x45 → i ≠ 0x33 → r2 i = r i := by
    intro i a b c d f g
    simp only [r2]; split
    · exact anim_frame r i b c a d f
    · rw [Ram.set_ne _ _ g]; exact anim_frame r i b c a d f
  have k3 : ∀ i, (hcell i ∨ i = 0x70E) → i ≠ 0x57 → r3 i = r i := by
    intro i hi h57
    have hne : i ≠ 0x705 ∧ i ≠ 0x700 ∧ i ≠ 0x70C ∧ i ≠ 0x703 ∧ i ≠ 0x45 ∧ i ≠ 0x33 := by
      rcases hi with (h|h|h|h|h|h|h|h|h|h|h|h|h)|h <;> subst h <;> decide
    show fricApply (r 0x0C) r2 i = r i
    rw [fric_frame _ _ _ hne.1 h57 hne.2.1]
    exact k2 i h57 hne.2.2.1 hne.2.2.2.1 hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2
  have h3 : r3 0x70E = 0 := by rw [k3 0x70E (Or.inr rfl) (by decide)]; exact h
  have s57 : onGroundApply r 0x57 = r3 0x57 := by
    rw [e, Ram.set_ne _ _ (by decide)]; exact mphApply_frame _ _ (by decide) (by decide) (by decide)
  rw [s57, e, hc_mph_set r3 h3, hc_spd (fun i hi h57 => k3 i (Or.inl hi) h57), mvC_spd]

/-- The air run (`LRAir` to the end of `MovePlayerVertically`). -/
theorem hc_air (r : Ram) (h : r 0x70E = 0) : hc (airApply r) = mvC (hc r) (airApply r 0x57) := by
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  let r3 := if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2
  have e : airApply r = gravApply r3 := rfl
  have k1 : ∀ i, (hcell i ∨ i = 0x70E) → i ≠ 0x57 → r1 i = r i := by
    intro i hi h57
    have hne : i ≠ 0x705 ∧ i ≠ 0x700 := by
      rcases hi with (h|h|h|h|h|h|h|h|h|h|h|h|h)|h <;> subst h <;> decide
    show (if r 0x0C = 0 then r else fricApply (r 0x0C) r) i = r i
    split
    · rfl
    · exact fric_frame _ _ _ hne.1 h57 hne.2
  have k3 : ∀ i, hcell i → gravApply r3 i = r2 i := by
    intro i hi
    have hne : i ≠ 0x416 ∧ i ≠ 0xCE ∧ i ≠ 0xB5 ∧ i ≠ 0x433 ∧ i ≠ 0x9F ∧ i ≠ 0x709 := by
      rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
    rw [grav_frame _ _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1]
    simp only [r3]; split
    · exact Ram.set_ne _ _ hne.2.2.2.2.2
    · rfl
  have h1 : r1 0x70E = 0 := by rw [k1 0x70E (Or.inr rfl) (by decide)]; exact h
  have s57 : airApply r 0x57 = r1 0x57 := by
    rw [e, k3 0x57 (by simp [hcell])]
    simp only [r2]; rw [Ram.set_ne _ _ (by decide)]; exact mphApply_frame _ _ (by decide) (by decide) (by decide)
  rw [s57, e, hc_frame k3, hc_mph_set r1 h1, hc_spd (fun i hi h57 => k1 i (Or.inl hi) h57), mvC_spd]

theorem hc_set_ne {r : Ram} {a : UInt16} (v : UInt8) (ha : ¬ hcell a) : hc (r.set a v) = hc r :=
  hc_frame fun i hi => Ram.set_ne _ _ (fun e => ha (e ▸ hi))

theorem not_hcell_789 : ¬ hcell 0x789 := by simp [hcell]
theorem not_hcell_709 : ¬ hcell 0x709 := by simp [hcell]

/-- The movement dispatch on `Player_State` for the concrete branches (`$1D` = 0, 1, 2). -/
def mvConc (r : Ram) : Ram :=
  if r 0x1D = 0 then onGroundApply (r.set 0x789 0x18)
  else if r 0x1D = 1 then jumpSwimApply (r.set 0x789 0x18)
  else fallingApply (r.set 0x789 0x18)

theorem hc_mvConc (r : Ram) (h : r 0x70E = 0) : hc (mvConc r) = mvC (hc r) (mvConc r 0x57) := by
  have h' : (r.set 0x789 0x18) 0x70E = 0 := by rw [Ram.set_ne _ _ (by decide)]; exact h
  have hs : hc (r.set 0x789 0x18) = hc r := hc_set_ne _ not_hcell_789
  unfold mvConc
  split
  · rw [hc_onGround _ h', hs]
  · split
    · unfold jumpSwimApply
      have h2 : jsPreApply (r.set 0x789 0x18) 0x70E = 0 := by
        unfold jsPreApply; split
        · rw [Ram.set_ne _ _ (by decide)]; exact h'
        · exact h'
      have hs2 : hc (jsPreApply (r.set 0x789 0x18)) = hc r := by
        unfold jsPreApply; split
        · rw [hc_set_ne _ not_hcell_709, hs]
        · exact hs
      rw [hc_air _ h2, hs2]
    · unfold fallingApply
      have h2 : ((r.set 0x789 0x18).set 0x709 ((r.set 0x789 0x18) 0x70A)) 0x70E = 0 := by
        rw [Ram.set_ne _ _ (by decide)]; exact h'
      rw [hc_air _ h2, hc_set_ne _ not_hcell_709, hs]

/-! ## The speed stays in −40..40 -/

/-- What `X_Physics` leaves for `ImposeFriction`. -/
def caps (r : Ram) : Prop := r 0x456 ≤ 0x28 ∧ 0xD8 ≤ r 0x450 ∧ r 0x701 ≤ 1

theorem caps_physics (r : Ram) : caps (physicsApply r) := by
  unfold caps physicsApply xPhysApply
  simp only [Ram.set, ↓reduceIte]
  generalize xPhysInOf (jumpApply r) = i
  obtain ⟨st, xa, at', lr, md, ab, rt, rs, en, fa⟩ := i
  simp only [xPhysics, Smb.Model.Play.tbl3]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem fric_speedOk (lr coll v mf2 lo hi maxR maxL : UInt8) (hv : speedOk v = true) (hR : maxR ≤ 0x28)
    (hL : 0xD8 ≤ maxL) (hh : hi ≤ 1) : speedOk (imposeFriction lr coll v mf2 lo hi maxR maxL).speed = true := by
  simp only [speedOk] at *
  unfold imposeFriction
  bv_decide

theorem anim_speed (xAbs sb movDir facing speed mf2 runSpeed : UInt8) :
    (animSpeed xAbs sb movDir facing speed mf2 runSpeed).speed = speed ∨
    (animSpeed xAbs sb movDir facing speed mf2 runSpeed).speed = 0 := by
  unfold animSpeed; dsimp only
  repeat' (first | (left; rfl) | (right; rfl) | split)

theorem speedOk_onGround (r : Ram) (hv : speedOk (r 0x57) = true) (hc' : caps r) :
    speedOk (onGroundApply r 0x57) = true := by
  let r2 := if r 0x0C = 0 then animApply r else (animApply r).set 0x33 (r 0x0C)
  have e : onGroundApply r 0x57 = fricApply (r 0x0C) r2 0x57 := by
    unfold onGroundApply
    rw [Ram.set_ne _ _ (by decide), mphApply_frame _ _ (by decide) (by decide) (by decide)]
  have k : ∀ i, i ≠ 0x57 → i ≠ 0x70C → i ≠ 0x703 → i ≠ 0x705 → i ≠ 0x45 → i ≠ 0x33 → r2 i = r i := by
    intro i a b c d f g
    simp only [r2]; split
    · exact anim_frame r i b c a d f
    · rw [Ram.set_ne _ _ g]; exact anim_frame r i b c a d f
  have s2 : r2 0x57 = (animOf r).speed := by
    simp only [r2]; split
    · exact anim_57 r
    · rw [Ram.set_ne _ _ (by decide)]; exact anim_57 r
  rw [e, fric_57]
  unfold fricOf
  obtain ⟨hR, hL, hh⟩ := hc'
  rw [k 0x456 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    k 0x450 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    k 0x701 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s2]
  apply fric_speedOk _ _ _ _ _ _ _ _ _ hR hL hh
  unfold animOf
  rcases anim_speed (r 0x700) (r 0x6FC) (r 0x45) (r 0x33) (r 0x57) (r 0x705) (r 0x703) with e | e <;>
    rw [e]
  · exact hv
  · decide

theorem speedOk_air (r : Ram) (hv : speedOk (r 0x57) = true) (hc' : caps r) :
    speedOk (airApply r 0x57) = true := by
  have e : airApply r 0x57 = (if r 0x0C = 0 then r else fricApply (r 0x0C) r) 0x57 := by
    unfold airApply
    rw [grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    split
    · rw [Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide),
        mphApply_frame _ _ (by decide) (by decide) (by decide)]
    · rw [Ram.set_ne _ _ (by decide), mphApply_frame _ _ (by decide) (by decide) (by decide)]
  rw [e]; split
  · exact hv
  · rw [fric_57]; unfold fricOf
    obtain ⟨hR, hL, hh⟩ := hc'
    exact fric_speedOk _ _ _ _ _ _ _ _ hv hR hL hh

theorem speedOk_mvConc (r : Ram) (hv : speedOk (r 0x57) = true) (hc' : caps r) :
    speedOk (mvConc r 0x57) = true := by
  have hv' : speedOk ((r.set 0x789 0x18) 0x57) = true := by rw [Ram.set_ne _ _ (by decide)]; exact hv
  have hc2 : caps (r.set 0x789 0x18) := by
    unfold caps; rw [Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide)]
    exact hc'
  unfold mvConc
  split
  · exact speedOk_onGround _ hv' hc2
  · split
    · unfold jumpSwimApply jsPreApply; split
      · apply speedOk_air
        · rw [Ram.set_ne _ _ (by decide)]; exact hv'
        · unfold caps; rw [Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide)]
          exact hc2
      · exact speedOk_air _ hv' hc2
    · unfold fallingApply
      apply speedOk_air
      · rw [Ram.set_ne _ _ (by decide)]; exact hv'
      · unfold caps; rw [Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide), Ram.set_ne _ _ (by decide)]
        exact hc2

/-! ## Scroll -/

/-- `ScrollHandler` on the cells, in 16-bit form (`lock` = `ScrollLock $723`, `lr` = `Left_Right_Buttons
$0C`). The clamp is in `GetXOffscreenBits`' terms: left if `R − P ≥ $8000`, or `R − P ≥ $38` and
`L − P < $8000`; right if `R − P < $10`. -/
def scC (a : HC) (lock lr : UInt8) : HC :=
  let q := a.xs + a.plat
  let s := lock == 0 && 0x50 ≤ a.p755 && a.t785 == 0 && (q - 1) &&& 0x80 == 0
  let y : UInt8 := if 0x70 ≤ a.p755 then q else if 2 ≤ q then q - 1 else q
  let L1 := if s then a.L + y.toUInt16 else a.L
  let R1 := if s then L1 + 0xFF else a.R
  let clL := 0x8000 ≤ R1 - a.P || (0x38 ≤ R1 - a.P && L1 - a.P < 0x8000)
  let clR := !clL && R1 - a.P < 0x10
  let P2 := if clL then L1 else if clR then R1 - 0x10 else a.P
  let stop := (clL && !(lr == 1)) || (clR && !(lr == 2))
  ⟨(P2 >>> 8).toUInt8, P2.toUInt8, a.sub, (L1 >>> 8).toUInt8, L1.toUInt8, (R1 >>> 8).toUInt8, R1.toUInt8, 0,
   (if stop then 0 else a.spd), q, a.p755, a.t785, a.fc⟩

section scroll
variable (r : Ram)

theorem scA_eq (i : UInt16) (h1 : (i < 8 || (0x180 ≤ i && i ≤ 0x1F9)) = false) :
    scrollApply r i = scrollRam 0xF5 r i := by
  simp only [scrollApply, h1, Bool.cond_false]

theorem gxoRam_eq (sp : UInt8) (m : Ram) (i : UInt16) (h4 : i ≠ 4) (h7 : i ≠ 7) (h5 : i ≠ 5) (h6 : i ≠ 6)
    (hs1 : i ≠ (0x100 ||| sp.toUInt16) &&& 0x7FF) (hs2 : i ≠ (0x100 ||| (sp + 255).toUInt16) &&& 0x7FF) :
    gxoRam 0 sp m i = m i := by
  simp only [gxoRam, beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h5,
    beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2, Bool.and_false,
    Bool.cond_false]

/-- `scrollRam` at a cell that is not `$3A1`, `$00`, `$86`, `$6D`, `$57` or the stack: `scrMid`. -/
theorem scR_mid (i : UInt16) (h1 : i ≠ 0x3A1) (h0 : i ≠ 0) (h86 : i ≠ 0x86) (h6D : i ≠ 0x6D) (h57 : i ≠ 0x57)
    (hs1 : i ≠ 0x1F5) (hs2 : i ≠ 0x1F4) (h4 : i ≠ 4) (h7 : i ≠ 7) (h5 : i ≠ 5) (h6 : i ≠ 6)
    (hs3 : i ≠ 0x1F3) (hs4 : i ≠ 0x1F2) : scrollRam 0xF5 r i = scrMid r i := by
  simp only [scrollRam, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h86,
    beq_eq_false_iff_ne.mpr h6D, beq_eq_false_iff_ne.mpr h57, Bool.and_false, Bool.cond_false]
  rw [show ((0x100 : UInt16) ||| (0xF5 : UInt8).toUInt16) &&& 0x7FF = 0x1F5 by decide,
    show ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 255).toUInt16) &&& 0x7FF = 0x1F4 by decide,
    beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2, Bool.cond_false, Bool.cond_false]
  exact gxoRam_eq _ _ _ h4 h7 h5 h6 (by rw [show ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 254).toUInt16) &&& 0x7FF = 0x1F3 by decide]; exact hs3)
    (by rw [show ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 254 + 255).toUInt16) &&& 0x7FF = 0x1F2 by decide]; exact hs4)

theorem mid_eq (i : UInt16) (a b c d e f g h k l : Bool) (h1 : (i == 0x6FF) = a) (h2 : (i == 0x775) = b)
    (h3 : (i == 0x73D) = c) (h4 : (i == 0x71C || i == 0x73F) = d) (h5 : (i == 0x71A) = e) (h6 : (i == 0) = f)
    (h7 : (i == 0x778) = g) (h8 : (i == 0x71D) = h) (h9 : (i == 0x71B) = k) (h10 : (i == 0x795) = l) :
    scrMid r i = bif a then scrPxs r else bif b then (bif scrolls r then scrAmt r else 0)
      else bif scrolls r && c then r 0x73D + scrAmt r
      else bif scrolls r && d then scrLeftX r
      else bif scrolls r && e then scrLeftPage r
      else bif scrolls r && f then scrLeftPage r &&& 1
      else bif scrolls r && g then (r 0x778 &&& 0xFE) ||| (scrLeftPage r &&& 1)
      else bif scrolls r && h then scrRightX r
      else bif scrolls r && k then scrRightPage r
      else bif scrolls r && l then 8 else r i := by
  simp only [scrMid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem e86 : scrollRam 0xF5 r 0x86 = bif clampLeft r || clampRight r then clampX r else r 0x86 := by
  cases hc : clampLeft r || clampRight r <;>
  · simp only [scrollRam, hc, (by decide : ((0x86 : UInt16) == 0x3A1) = false), (by decide : ((0x86 : UInt16) == 0) = false), (by decide : ((0x86 : UInt16) == 0x86) = true), (by decide : ((0x86 : UInt16) == 0x6D) = false), (by decide : ((0x86 : UInt16) == 0x57) = false), (by decide : ((0x86 : UInt16) == ((0x100 : UInt16) ||| (0xF5 : UInt8).toUInt16) &&& 0x7FF) = false), (by decide : ((0x86 : UInt16) == ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 255).toUInt16) &&& 0x7FF) = false), Bool.false_and, Bool.cond_false, Bool.and_false, Bool.true_and,
      Bool.cond_true, Bool.false_or, Bool.and_true]
    try rw [gxoRam_eq _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mid_eq _ _ false false false false false false false false false false (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    try simp only [Bool.cond_false, Bool.and_false]

theorem e6D : scrollRam 0xF5 r 0x6D = bif clampLeft r || clampRight r then clampPage r else r 0x6D := by
  cases hc : clampLeft r || clampRight r <;>
  · simp only [scrollRam, hc, (by decide : ((0x6D : UInt16) == 0x3A1) = false), (by decide : ((0x6D : UInt16) == 0) = false), (by decide : ((0x6D : UInt16) == 0x86) = false), (by decide : ((0x6D : UInt16) == 0x6D) = true), (by decide : ((0x6D : UInt16) == 0x57) = false), (by decide : ((0x6D : UInt16) == ((0x100 : UInt16) ||| (0xF5 : UInt8).toUInt16) &&& 0x7FF) = false), (by decide : ((0x6D : UInt16) == ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 255).toUInt16) &&& 0x7FF) = false), Bool.false_and, Bool.cond_false, Bool.and_false, Bool.true_and,
      Bool.cond_true, Bool.false_or, Bool.and_true]
    try rw [gxoRam_eq _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mid_eq _ _ false false false false false false false false false false (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    try simp only [Bool.cond_false, Bool.and_false]

theorem e57 : scrollRam 0xF5 r 0x57 = bif stopsSpeed r then 0 else r 0x57 := by
  cases hs : stopsSpeed r <;>
  · simp only [scrollRam, hs, (by decide : ((0x57 : UInt16) == 0x3A1) = false), (by decide : ((0x57 : UInt16) == 0) = false), (by decide : ((0x57 : UInt16) == 0x86) = false), (by decide : ((0x57 : UInt16) == 0x6D) = false), (by decide : ((0x57 : UInt16) == 0x57) = true), (by decide : ((0x57 : UInt16) == ((0x100 : UInt16) ||| (0xF5 : UInt8).toUInt16) &&& 0x7FF) = false), (by decide : ((0x57 : UInt16) == ((0x100 : UInt16) ||| ((0xF5 : UInt8) + 255).toUInt16) &&& 0x7FF) = false), Bool.false_and, Bool.cond_false, Bool.and_false, Bool.true_and,
      Bool.cond_true, Bool.false_or, Bool.and_true]
    try rw [gxoRam_eq _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mid_eq _ _ false false false false false false false false false false (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    try simp only [Bool.cond_false, Bool.and_false]

theorem e3A1 : scrollRam 0xF5 r 0x3A1 = 0 := by simp [scrollRam]

theorem objX_mid : objX (scrMid r) 0 = r 0x86 := by
  unfold objX
  rw [show ((0x86 : UInt8) + 0).toUInt16 &&& 0x7FF = 0x86 by decide,
    mid_eq r 0x86 false false false false false false false false false false (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp

theorem objPage_mid : objPage (scrMid r) 0 = r 0x6D := by
  unfold objPage
  rw [show ((0x6D : UInt8) + 0).toUInt16 &&& 0x7FF = 0x6D by decide,
    mid_eq r 0x6D false false false false false false false false false false (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp

set_option maxHeartbeats 2000000 in
theorem hc_scroll : hc (scrollApply r) = scC (hc r) (r 0x723) (r 0x0C) := by
  simp only [hc]
  rw [scA_eq r 0x6D (by decide), scA_eq r 0x86 (by decide), scA_eq r 0x400 (by decide), scA_eq r 0x71A (by decide), scA_eq r 0x71C (by decide), scA_eq r 0x71B (by decide), scA_eq r 0x71D (by decide), scA_eq r 0x3A1 (by decide), scA_eq r 0x57 (by decide), scA_eq r 0x6FF (by decide), scA_eq r 0x755 (by decide), scA_eq r 0x785 (by decide), scA_eq r 0x09 (by decide)]
  rw [scR_mid r 0x400 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x71A (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x71C (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x71B (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x71D (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x6FF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x755 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x785 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), scR_mid r 0x09 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [e86, e6D, e57, e3A1]
  rw [mid_eq r 0x400 false false false false false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71A false false false false true false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71C false false false true false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71B false false false false false false false false true false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71D false false false false false false false true false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x6FF true false false false false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x755 false false false false false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x785 false false false false false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x09 false false false false false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [clampLeft, clampRight, clampX, clampPage, stopsSpeed, scrBits, gxoBits, gxoR, gxoL, objX_mid,
    objPage_mid]
  rw [mid_eq r 0x71A false false false false true false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71C false false false true false false false false false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71B false false false false false false false false true false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mid_eq r 0x71D false false false false false false false true false false (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [scrolls, scrAmt, scrPxs, scrLeftX, scrLeftPage, scrRightX, scrRightPage, offBits, edgePageDiff,
    scC, HC.P, HC.L, HC.R, pos16, HC.mk.injEq, Bool.cond_true, Bool.cond_false, Bool.and_true, Bool.and_false,
    Bool.false_and, Bool.true_and]
  simp only [bne]
  bv_decide

end scroll

/-! ## The composition -/

/-- Timers, movement and scroll on the cells are `stepC`'s move with no impede and `$0755` not written.
The ROM scrolls for `Player_X_Scroll + Platform_X_Scroll ∈ 1..$80`, `stepC` for `1..$7F`; they agree
here because the sum is `A ∈ −3..3` (`speedOk sp`, `$03A1 = 0`). -/
theorem scC_mvC_tmC (a : HC) (tdec : Bool) (sp lock lr : UInt8) (hs : speedOk sp = true) (hp : a.plat = 0) :
    scC (mvC (tmC a tdec) sp) lock lr =
      stepC a .move sp tdec (!(lock == 0)) ((scC (mvC (tmC a tdec) sp) lock lr).spd == 0) 0 true := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  change plat = 0 at hp
  subst hp
  simp only [speedOk] at hs
  simp only [scC, mvC, tmC, stepC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16, HC.mk.injEq]
  bv_decide

theorem ctrlIn_70E (r : Ram) : ctrlInApply r 0x70E = r 0x70E := by
  simp only [ctrlInApply, (by decide : ((0x70E : UInt16) == 0x6FC) = false),
    (by decide : ((0x70E : UInt16) == 0x0A) = false), (by decide : ((0x70E : UInt16) == 0x0C) = false),
    (by decide : ((0x70E : UInt16) == 0x0B) = false), Bool.cond_false]
  cases r 0x0E == 0x0B <;> rfl

theorem pre_70E (r : Ram) : physicsApply (crouchApply (ctrlInApply r)) 0x70E = r 0x70E := by
  unfold physicsApply
  rw [xPhysApply_frame _ _ (by simp), jumpApply_frame _ _ (by simp)]
  show crouchApply (ctrlInApply r) 0x70E = r 0x70E
  simp only [crouchApply, (by decide : ((0x70E : UInt16) == 0x714) = false), Bool.cond_false]
  exact ctrlIn_70E r

/-- **The concrete part of a moving play run.** `r` is the run's start, `r0` the RAM after `pause`
(`hc r0 = hc r`, not paused), `r1` the RAM after the opaque `core` (`hc r1 = hc (timersApply r0)`).
Then `ctrlIn`, `msPre` (not climbing: `physicsApply ∘ crouchApply` is `msPreApply`), the movement
(`$1D` = 0, 1, 2), `ctrl2`, `scroll`, `offs` (`id`) and `rel` give `stepC (hc r) .move` with the speed
`sp` the movement leaves, the timers' `tdec`, `ScrollLock` as `lock`, no impede, and `$0755` kept. -/
theorem play_concrete (r r0 r1 : Ram) (hr0 : hc r0 = hc r) (hnp : r0 0x776 &&& 1 = 0)
    (hr1 : hc r1 = hc (timersApply r0)) (h70E : r1 0x70E = 0) (hs : speedOk (r 0x57) = true)
    (hplat : r 0x3A1 = 0) :
    let m := mvConc (physicsApply (crouchApply (ctrlInApply r1)))
    speedOk (m 0x57) = true ∧
    ∃ zs, hc (relApply (scrollApply (ctrl2Apply m))) =
      stepC (hc r) .move (m 0x57) (tdecOf r0) (!(ctrl2Apply m 0x723 == 0)) zs 0 true := by
  intro m
  let x := physicsApply (crouchApply (ctrlInApply r1))
  have hx : hc x = hc r1 := by
    show hc (physicsApply (crouchApply (ctrlInApply r1))) = hc r1
    rw [hc_physicsApply, hc_crouchApply, hc_ctrlInApply]
  have h1 : hc r1 = tmC (hc r) (tdecOf r0) := by rw [hr1, hc_timers r0 hnp, hr0]
  have hx57 : x 0x57 = r 0x57 := by
    have := congrArg HC.spd (hx.trans h1)
    simpa [hc, tmC] using this
  have hcap : caps x := caps_physics _
  have hsp : speedOk (m 0x57) = true := speedOk_mvConc x (by rw [hx57]; exact hs) hcap
  refine ⟨hsp, ?_⟩
  have hm : hc m = mvC (tmC (hc r) (tdecOf r0)) (m 0x57) := by
    show hc (mvConc x) = _
    rw [hc_mvConc x (by show physicsApply (crouchApply (ctrlInApply r1)) 0x70E = 0; rw [pre_70E]; exact h70E), hx, h1]
  have hp : (hc r).plat = 0 := hplat
  rw [hc_relApply, hc_scroll, hc_ctrl2Apply, hm, scC_mvC_tmC _ _ _ _ _ hsp hp]
  exact ⟨_, rfl⟩

end Smb.Bound.SpeedPlay

#print axioms Smb.Bound.SpeedPlay.play_concrete
#print axioms Smb.Bound.SpeedPlay.hc_timers_paused

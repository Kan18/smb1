import Smb.Level.Surface.WideTurns

/-!
# `FullTurn` from a frame of normal control before the pole

`Turn.full`: `Steer.Turn` gives `Wide.FullTurn`. `Track.full`: so does every tick from `Track`, if he is `Able` and nothing touches him (`Clear`).
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem next_ne (b : UInt8) : b + 1 ≠ b := by bv_decide

theorem Turn.full {n : Nat} {r r' : Ram} (t : Turn n r r') : Wide.FullTurn r r' := by
  cases t with
  | paused same _ => exact .paused same
  | goes s q same does real _ _ turn free small => exact .goes s q same real does (by rw [turn]; exact next_ne _) free small
  | grabs s q same does at_ height _ _ free _ => exact .grabs s q same at_ does height free
  | leaves e _ does _ _ _ => exact .leaves does

/-- **One tick, as `strides_of_turns` asks for it.** -/
theorem Track.full (E : Elsewise) (B : Boxes) {k n m : Nat} (hn : n ≤ 401) {c c' : Plan.Core} (h : Track k n c) (a : Able c.p.ram) (f : Clear c.p.ram)
    (t : Tick oneOne c m c') : m = 1 ∧ Wide.FullTurn c.p.ram c'.p.ram :=
  have y := (turn_frame E B hn h.entry a f h.herd h.coins).2 m c' t
  ⟨y.1, y.2.ram.2.full⟩

#print axioms Track.full
end Smb.Level.Surface.Steer

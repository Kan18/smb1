import Smb.Level.Play.SixQuiet
import Smb.Level.Surface.CommonBase

/-!
# The sixth slot's number is 0 from the exit pipe to the pole

`kept_six`: beside `NoUp`, `$131` = 0 is carried. The sixth slot is empty or holds a flag (`Herd`, and `NoUp`), so nothing scores there.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {n q B : Nat} {c c' : Plan.Core}

theorem Busied.mute (h : Busied n q c) (u : Prize.NoUp c.p.ram) : Prize.Mute c.p.ram := by
  rcases h.roamed.herd.six with k | k
  · exact .inl (by simpa [VS.mem] using k (0x14, .set [0]) (List.mem_singleton.2 rfl))
  · have k : c.p.ram 0x1B = 0x2E ∨ c.p.ram 0x1B = 0x30 ∨ c.p.ram 0x1B = 0x31 := by simpa [VS.mem] using k (0x1B, .set [0x2E, 0x30, 0x31]) (List.mem_singleton.2 rfl)
    exact .inr (k.resolve_left u)

/-- **A tick.** -/
theorem Busied.six (h : Busied n q c) (hq : q < 1910) (u : Prize.NoUp c.p.ram) (z : c.p.ram 0x131 = 0) {m : Nat} (t : Tick oneOne c m c') : c'.p.ram 0x131 = 0 := by
  have m : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA := h.mode.imp (·.1) (·.1)
  exact Area.six_quiet last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred hq) (m.elim .inl fun e => .inr (.inr (.inl e))) (h.laid.opened.no_prize h.laid.opened.deep) u (h.mute u) z _ c' t

theorem arrival_six : (gAt Smb.Bound.Sweep.Rise.arrival.g 0x131).sub (.set [0]) = true := by native_decide
theorem _root_.Smb.Level.Room.Risen.six (h : Risen c) : c.p.ram 0x131 = 0 := by simpa [VS.mem] using VS.sub_sound arrival_six (h.fits.glob 0x131)

/-- **It is carried**, beside the power-ups. -/
theorem kept_six : Kept fun _ c => Prize.NoUp c.p.ram ∧ c.p.ram 0x131 = 0 where
  start _ _ h := ⟨h.no_up, h.six⟩
  next hq s b t _ := ⟨(b.no_up (by omega) s.1 t).1, b.six (by omega) s.1 s.2 t⟩

#print axioms Busied.six
#print axioms kept_six
end Smb.Level.Surface.Common

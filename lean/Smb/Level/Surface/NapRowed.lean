import Smb.Level.Surface.NapKept
import Smb.Level.Surface.LaneTick

/-! # In their row no flat goomba gets up before the last frames -/
namespace Smb.Level.Surface.Naps
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Score (woken)

variable {n q : Nat} {c c' : Plan.Core} {r : Ram}

/-- In their row none falls. -/
theorem _root_.Smb.Level.Surface.Lanes.Rowed.firm (h : Lanes.Rowed r) : Firm r := by
  have go (k : Foe) (h : Lanes.Lane k r) (on : r k.on = 1) (kind : r k.kind = 6) (st : r k.state = 2) : False := by
    obtain ⟨q, a⟩ := h
    cases q with
    | off => have := a (k.on, .set [0]) (by simp [Lanes.laneC, offFoe]); rw [on] at this; cases this
    | flag => have := a (k.kind, .set [0x31]) (by simp [Lanes.laneC, flagC]); rw [kind] at this; cases this
    | dead =>
      have := a (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]) (by simp [Lanes.laneC, deadFoe]); rw [st] at this; cases this
    | live => have := a (k.state, .set [0, 4]) (by simp [Lanes.laneC, rowOn]); rw [st] at this; cases this
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact go 0 h.1
  · exact go 1 h.2

/-- **Nobody wakes**, where both are in their row behind the tick. -/
theorem woken_rowed (h : Naps q c.p.ram) (l : 1015 ≤ q) (hq : q < last) (b : Smb.Level.Surface.Common.Busied n q c) {m : Nat} (t : Tick oneOne c m c') (u : Lanes.Rowed c'.p.ram) :
    woken c.p.ram c'.p.ram = 0 := woken_zero h l hq b t u.firm

#print axioms woken_rowed
end Smb.Level.Surface.Naps

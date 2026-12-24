import Smb.Level.Surface.TendDone
import Smb.Level.Surface.TendStraight
import Smb.Level.Surface.EdgeReach
import Smb.Level.Surface.CommonClass
import Smb.Level.Surface.LaidCharts
import Smb.Level.Surface.OpenClose
import Smb.Level.Surface.VoidSet

/-!
# In front of a grab the stage at the pole is set

`Path.reach`: in front of a grab he is at pixel 3155.5 or further, so (`Path.reach_edge`) the screen's left edge is at pixel `$B60` or further. Of what is carried only `Voided` is used.
`stage_at`: `Remains.stage`, from `Tended` and `Voided`; the blocks at rest (`idle`) and the rows above the way (`sky`) are the premises that are left.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

variable {n q : Nat} {c c' : Plan.Core}

/-- **Where he is in front of a grab.** -/
theorem Path.reach (h : Path n q c) (hn : n ≤ 401) (V : Void.Voided c.p.ram) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : 807808 ≤ placeR c.p.ram := by
  have lo : 770432 ≤ placeR c.p.ram := Int.not_lt.1 fun lo => by
    have e := ((h.toFree.far (by omega) lo).2 1 c' t).2
    cases e with
    | free e => obtain ⟨_, _, F⟩ := e; rcases on with o | o <;> rw [F.play.mode] at o <;> exact absurd o (by decide)
    | hurt _ o => unfold Hits.Out at o; rcases on with e | e <;> rw [e] at o <;> exact absurd o (by decide)
    | leaves d => rcases on with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  have f := h.fitE (charts pole_told h.laid V.bare h.wide h.way.left h.play.mode).ground
  refine Steer.edge_reach hn h.roamed.entry ⟨h.play.mode, h.play.freeze, h.play.size⟩ h.quiet f h.roamed.herd (fun near => ?_) lo t on
  have d := (h.wide.dist (by decide)).2.1
  have p := Wide.place_px c.p.ram
  have e := screen_left c.p.ram
  exact Tend.straight_of_map h.laid.opened h.laid.timely.keel (by rw [e]; show 2864 ≤ _; omega)

/-- **Where the screen stands in front of a grab.** -/
theorem Path.reach_edge (h : Path n q c) (r : 807808 ≤ placeR c.p.ram) : 0xB60 ≤ (hc c.p.ram).L.toNat := by
  have d := (h.wide.dist (by decide)).2.1
  have p := Wide.place_px c.p.ram
  omega

/-- **The stage at the pole is set in front of a grab.** -/
theorem stage_at (hq : q < 1416) (T : Tend.Tended c.p.ram) (V : Void.Voided c.p.ram) (h : Path n q c) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5)
    (idle : Map.Known Home.idle c.p.ram) (sky : Map.Known Home.clearSky c.p.ram) : Steer.Stage c.p.ram := by
  have w := h.wide.high
  exact Tend.stage_of T h.toHim.bare h.fit.upright.page (h.reach_edge (h.reach (by have := h.few hq; omega) V t on)) (by omega) idle sky

#print axioms stage_at
end Smb.Level.Surface.Common

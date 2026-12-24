import Smb.Level.Surface.MapRun
import Smb.Level.Surface.DueDry
import Smb.Level.Surface.DueChecks

/-!
# The loader keeps up with the screen from the exit pipe on

`Keel 0`: between two frames the loader's place is 384 pixels from the screen's left edge, and with `t` tasks left `$73D + 3 t ≤ 23`, or `$73D ≤ 31` with none left.

`Timely` is `Keel 0`, and no coin's tile in the block buffer (`Dry`): he who takes a coin leaves `$773` = 6 behind, and the loader is skipped for that frame.

* `Risen.timely`: it holds when he comes out of the exit pipe.
* `Ride.keel`: a frame from normal control keeps it, in both stages (`walk`, `near`), paused or not, however it ends.
* `Charted.kept`: `Charted.next` with it. `Handed.calls`, `Handed.base`: where the loader is at the handover, without an assumption about `$73D`.
* `Keel.column`: which column is drawn for a screen.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Opening33 (X)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Due (walk_due near_due walkDock nearDock late_all walk_need near_need)

variable {F : Nat → X → Nat → Prop} {N n b l : Nat} {c : Plan.Core} {r : Ram}

theorem walk_keel (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryWalk.Between c) (h : Unjolted F n c.p.ram)
    (T : Truck True Due.dryWalk.listEnd b 0 l c.p.ram) (hb : b + 3 ≤ 3069) (hl : l + 3 < 0xFF00) (g : Keel 0 c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Timely c'.p.ram := by
  have x := walk_due.frame (D := walkDock) R hn he h T (fun _ => hb) hl g walk_need
  rw [Due.dryWalk_spec] at x
  exact ⟨x.1, fun m c' t => have y := x.2 m c' t; ⟨y.1, y.2.2, ((Due.dried Due.dried_walk).1 y.2.1).2⟩⟩

theorem near_keel (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryNear.Between c) (h : Unjolted F n c.p.ram)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ l) (hl : l + 3 < 0xFF00) (g : Keel 0 c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Timely c'.p.ram := by
  have x := near_due.frame (D := nearDock late_all) (b := 0) R hn he h ⟨fun i => i.elim, fun i => i.elim, low, high⟩ (fun i => i.elim) hl g (near_need _)
  rw [Due.dryNear_spec] at x
  exact ⟨x.1, fun m c' t => have y := x.2 m c' t; ⟨y.1, y.2.2, ((Due.dried Due.dried_near).1 y.2.1).2⟩⟩

/-- **From normal control a frame keeps it, in both stages.** -/
theorem Ride.keel (R : Runner 3155 N F) (hn : n < N) (hl : l + 3 < 0xFF00) (h : Ride (Unjolted F n) l c) (g : Timely c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Timely c'.p.ram := by
  rcases h with ⟨w, ld, le⟩ | w
  · exact fun m c' t => ((walk_keel R hn (Due.dried_entry Due.dried_walk w.entry g.dry) w.phase (b := 3066)
      ⟨fun _ => by rw [Due.dryWalk_end, ← walk_end]; exact ld, fun _ => le, w.low, w.high⟩ (by decide) hl g.keel).2 m c' t).2
  · exact fun m c' t => ((near_keel R hn (Due.dried_entry Due.dried_near w.entry g.dry) w.phase w.low w.high hl g.keel).2 m c' t).2

/-- **With the screen at pixel `s` every column before `c` is drawn or in work**, if `16 c ≤ s + 353`: at most 31 pixels are due. -/
theorem Keel.column (g : Keel 0 r) {k : Nat} (h : 16 * k ≤ Scroll.screen r + 353 + 15) : k ≤ Smb.Sum.column r + rest r := by
  have a := g.gap
  have : (r 0x73D).toNat ≤ 31 := by have := g.count; split at this <;> omega
  unfold ahead at a; omega

/-- The screen's left edge is left of him, always. -/
theorem screen_pace (r : Ram) : 256 * Scroll.screen r < pace r := by
  have := left_le (hc r)
  rw [← screen_left] at this
  unfold pace; omega

namespace Map

/-- **`Charted.next`, and the loader is in time.** -/
theorem Charted.kept (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Charted F n c) (g : Timely c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' →
      m = 1 ∧ Timely c'.p.ram ∧ (Charted F (n + 1) c' ∨ Handed F (n + 1) c' ∨ c'.p.ram 0x0E ≠ 8) := by
  have x := h.next R hN hn
  have k := near_keel R hn (Due.dried_entry Due.dried_near h.near g.dry) h.run h.truck.low h.truck.high (by omega) g.keel
  exact ⟨x.1, fun m c' t => ⟨(x.2 m c' t).1, (k.2 m c' t).2, (x.2 m c' t).2⟩⟩

/-- At the handover 73 to 80 calls are done. -/
theorem Handed.calls (h : Handed F n c) (g : Keel 0 c.p.ram) :
    ∃ i, 73 ≤ i ∧ i ≤ 80 ∧ Known (own i ++ (tiles i).filter (·.1 < 0x5B0)) c.p.ram := Course.calls h (by have := g.scrolled (by decide); omega)
theorem Handed.base (h : Handed F n c) (g : Keel 0 c.p.ram) (a : UInt16) (ha : footing a = true) (low : a < 0x5B0) : c.p.ram a = poleMap a :=
  Course.base h (by have := g.scrolled (by decide); omega) a ha low

end Map

#print axioms Ride.keel
#print axioms Map.Charted.kept
#print axioms Map.Handed.calls
#print axioms Map.Handed.base
end Smb.Level.Surface

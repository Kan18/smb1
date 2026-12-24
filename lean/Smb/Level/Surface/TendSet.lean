import Smb.Level.Surface.TendStage
import Smb.Level.Surface.CommonSet

/-!
# `Tended` as a class beside the common one

`tended_next`: a tick from normal control or from an injury keeps `Tended`, unless he takes the pole or dies. `kept_tended`: so it is `Common.Kept`; it does not look at the charge.
`Paged`: what is asked for besides `Common.Busied`: `$B5` is at most 1 in front of the tick. `Path`, `Sick` and `Leap` have it, `Busied` does not say it (below the screen `$723` gets 1).
`stage_of`: `Steer.Stage` in front of a grab, with the blocks at rest (`idle`) and the rows above the way (`sky`) as premises; `way_of`: the way itself is in the sheets of the map.
-/
namespace Smb.Level.Surface.Tend
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

variable {r : Ram} {n q : Nat} {c c' : Plan.Core}

/-- He is not below the screen in front of a tick. -/
def Paged : Prop := ∀ {n q : Nat} {c : Plan.Core}, Common.Busied n q c → c.p.ram 0xB5 ≤ 1

theorem tended_next (K : Checks) (B : Common.Bare n q c) (mode : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) (page : c.p.ram 0xB5 ≤ 1) (h : Tended c.p.ram) (t : Tick oneOne c 1 c')
    (on : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : Tended c'.p.ram := by
  rcases B.laid.tended K h (by rcases mode with e | e <;> rw [e] <;> decide) B.untouched page t with x | x | x | x
  · exact x
  all_goals exact absurd on (by rw [x]; decide)

/-- **It is carried.** -/
theorem kept_tended (K : Checks) (P : Paged) : Common.Kept fun _ c => Tended c.p.ram where
  start _ _ h := h.tended
  next _ h B t on := tended_next K B.toBare (B.mode.imp (·.1) (·.1)) (P B) h t on

/-- The sheets of `Opened` have `Home.way` behind 81 calls of the loader. -/
theorem way_told : ([Open.soonSheet, Open.lastSheet].all fun S => S.calls.all fun i => decide (Bed.endOf i ≤ 204) || Home.way.all (Smb.Level.Surface.Map.tells (S.stateOf i ++ S.extra))) = true := by native_decide
/-- **`Stage.way` from the map**, with the screen's left edge at `loadFrom` or further. -/
theorem way_of (h : Opened r) (g : Keel 0 r) (lo : loadFrom ≤ Scroll.screen r) : Smb.Level.Surface.Map.Known Home.way r := by
  have go {S : Bed.Sheet} (m : S ∈ [Open.soonSheet, Open.lastSheet]) (p : (S.calls.all (Bed.placed S)) = true) (h : S.Holds r) : Smb.Level.Surface.Map.Known Home.way r := by
    obtain ⟨e, i, hi, k⟩ := h
    have a := (Bed.placed_end (List.all_eq_true.1 p i hi) k).1
    have b := g.gap
    have f := keel_few g
    have z : loadFrom = 2912 := rfl
    have t := List.all_eq_true.1 (List.all_eq_true.1 way_told S m) i hi
    rw [Bool.or_eq_true, decide_eq_true_eq] at t
    have t := t.resolve_left (by omega)
    exact fun d hd => Smb.Level.Surface.Map.tells_mem (List.all_eq_true.1 t d hd) fun x hx => (List.mem_append.1 hx).elim (k x) (e x)
  exact h.elim (go (by simp) Open.soon_placed) (go (by simp) Open.last_placed)

/-- `Missing.stage`, with the screen's left edge from `$B60` to `$C84` and the blocks at rest and the rows above the way as premises. -/
theorem stage_of (h : Tended c.p.ram) (B : Common.Bare n q c) (page : c.p.ram 0xB5 ≤ 1) (lo : 0xB60 ≤ (hc c.p.ram).L.toNat) (hi : (hc c.p.ram).L.toNat ≤ 0xC84)
    (idle : Smb.Level.Surface.Map.Known Home.idle c.p.ram) (sky : Smb.Level.Surface.Map.Known Home.clearSky c.p.ram) : Steer.Stage c.p.ram := by
  have e := screen_left c.p.ram
  have lo : loadFrom ≤ Scroll.screen c.p.ram := by rw [e]; exact lo
  exact h.stage B.laid.timely.keel lo (by rw [e]; exact hi) page idle (way_of B.laid.opened B.laid.timely.keel lo) sky

#print axioms tended_next
#print axioms stage_of
end Smb.Level.Surface.Tend

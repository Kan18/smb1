import Smb.Level.Surface.CommonStart
import Smb.Level.Surface.SoledNear
import Smb.Level.Surface.WideTimeless
import Smb.Level.Surface.SkyCarry
import Smb.Level.Surface.LaidEdge
import Smb.Level.Surface.PoleTiles
import Smb.Level.Surface.StandRove

/-!
# The common class, in normal control

`Him n q c`: what is carried from the exit pipe to the pole for a Mario of any size, whatever he is doing: the enemies after at most `n` movements, the map (`Laid`), his height and speed, and where
the screen stands. `Free`: that, and he is in normal control.

`Free.far`: a tick from `Free` left of pixel 3009.5 ends in `Free`, or something has interrupted him, or he is in a pipe or a hole.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Rove FitW NextF Rims)
open Smb.Level.Play.Idle (Frozen Stood)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Soon

variable {n q m : Nat} {c c' : Plan.Core}

/-- **What everybody keeps**, whatever he is doing. -/
structure Him (n q : Nat) (c : Plan.Core) : Prop where
  roamed : Roamed 1015 n q c
  laid : Laid c
  aloft : Falling.Aloft c.p.ram
  rove : Rove c.p.ram
  high : High c.p.ram
  wide : Wide.Whole 3162 c.p.ram
  untouched : Untouched c.p.ram
  /-- There is time enough on the timer up to charge 1416 and far beyond. -/
  time : 4515 ≤ Play.left c.p.ram + q

/-- **In normal control.** -/
structure Free (n q : Nat) (c : Plan.Core) : Prop extends Him n q c where
  play : Falling.Playing c.p.ram
  quiet : c.p.ram 0x791 = 0 ∨ c.p.ram 0x791 = 1 ∨ (c.p.ram 0x791 = 2 ∧ Falling.Downed 0 c.p.ram ∧ Falling.Downed 1 c.p.ram)

theorem Free.sound (h : Free n q c) : Falling.Sound c.p.ram := ⟨h.aloft, h.play, h.quiet⟩

theorem _root_.Smb.Level.Room.Risen.free (hq : 1015 ≤ q) (l : 3500 ≤ Play.left c.p.ram) (h : Risen c) : Free 0 q c :=
  have s := Falling.risen_sound h
  ⟨⟨(h.roaming hq).toRoamed, h.laid, s.aloft, h.rove, Wide.risen_high h, h.wide (by decide), h.on_map.untouched, by omega⟩, s.play, s.quiet⟩

theorem Him.entry (h : Him n q c) : Entry last.Between c := h.laid.ride.near.1.widen near_last_area
theorem Him.hundred (h : Him n q c) (hq : q < 1910) : 100 ≤ count c.p.ram := by
  have := Wide.clock24' h.untouched
  have := h.time
  unfold Play.left at this; omega

/-- The timer and the star flag behind a tick, whatever he does, unless he is on the walk to the castle or dead. -/
theorem Him.timed (h : Him n q c) (e5 : c.p.ram 0x0E ≠ 5) (e6 : c.p.ram 0x0E ≠ 6) (t : Tick oneOne c 1 c') (play : c'.p.ram 0x772 = 3) :
    Untouched c'.p.ram ∧ 4515 ≤ Play.left c'.p.ram + (q + 1) := by
  have u := h.untouched
  have := h.time
  have r := (Area.clock_runs last_fits h.entry u.timer u.task e5 (tick_of main_spec t) play).2.2.2
  exact ⟨Area.untouched_next last_fits h.entry u (fun k => k.elim e5 e6) t play, by unfold Play.left at *; omega⟩

theorem Him.fit (h : Him n q c) : FitW c.p.ram :=
  .of_whole h.wide (by decide) h.aloft.toAiry h.rove.grounded h.rove.page fun z => UInt8.le_trans (by decide) (h.high.top z)

theorem foe_cells : ∀ a ∈ allKept.held, a ∈ Steer.cells := by
  have t : (allKept.held.all fun a => Steer.cells.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 t a ha

/-- **How a tick ends.** -/
inductive Ends (n q : Nat) (c c' : Plan.Core) : Prop
  | free (h : ∃ n', (n' = n ∨ n' = n + 1) ∧ Free n' (q + 1) c')
  | hurt (herd : Roamed 1015 (n + 1) (q + 1) c') (out : Hits.Out c'.p.ram)
  | leaves (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)

/-- Where the screen stands behind a tick from normal control, left of pixel 3152.5. -/
theorem Free.whole (h : Free n q c) (hi : placeR c.p.ram < 807040) (t : Tick oneOne c m c') (left : placeR c'.p.ram < 3162 * 256) : Wide.Whole 3162 c'.p.ram := by
  obtain ⟨e8, z7, z⟩ := h.play
  rcases h.laid.ride with ⟨g, a, b⟩ | g
  · exact Wide.walk_whole (by decide) g.entry h.wide e8 z7 z hi a b t left
  · exact Wide.near_whole (by decide) g.entry h.wide e8 z7 z hi g.low t left

/-- **One tick left of pixel 3009.5.** -/
theorem Free.far (h : Free n q c) (hn : n ≤ 5000) (hi : placeR c.p.ram < 770432) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Ends n q c c' := by
  have x := Steer.edge_seen hn h.roamed.entry h.sound h.fit h.roamed.herd h.rove h.laid.map hi
  have y := h.laid.goes_whole h.fit h.wide (by decide) h.play (by omega)
  have hq := h.roamed.clock
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨one, E, e⟩ := x.2 m c' t
  obtain ⟨_, _, _, L⟩ := y.2 m c' t
  have up (e8 : c'.p.ram 0x0E = 8) : High c'.p.ram := h.high.frame Falling.run_checked hn h.roamed.entry h.sound h.roamed.herd h.rove.page m c' t e8
  have map (e8 : c'.p.ram 0x0E = 8) : Laid c' := by
    rcases L with (e | e) | e | L
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e.1 (by decide)
    · exact L.1
  obtain rfl := one
  have T := h.timed (by rw [h.play.mode]; decide) (by rw [h.play.mode]; decide) t E.ram.mem.base.2.1
  have on {n' : Nat} (nn : n' = n ∨ n' = n + 1) (s : Falling.Sound c'.p.ram) (v : Rove c'.p.ram) (H : Herd n' n' c'.p.ram) (p : placeR c'.p.ram ≤ placeR c.p.ram + 767) : Ends n q c c' :=
    .free ⟨n', nn, ⟨⟨by omega, E, H⟩, map s.play.mode, s.aloft, v, up s.play.mode, h.whole (by omega) t (by omega), T.1, T.2⟩, s.play, s.quiet⟩
  refine ⟨rfl, ?_⟩
  rcases e with e | e
  · cases e with
    | paused s v same _ => exact on (.inl rfl) s v (h.roamed.herd.same fun a ha => same a (foe_cells a ha)) (by rw [same.dist.2.2]; omega)
    | goes s v H _ _ up => exact on (.inr rfl) s v H (by omega)
    | hurt H o => exact .hurt ⟨by omega, E, H⟩ o
    | leaves _ d => exact .leaves d
    | holds _ d _ =>
      rcases L with (e | e) | e | ⟨_, _, _, e | ⟨e | e | e, _⟩, _⟩
      all_goals first | (rw [e] at d; exact absurd d (by decide)) | (rw [e.1] at d; exact absurd d (by decide))
  · exact on (.inr rfl) e.sound e.rove e.herd e.rim.most

/-! ## Frozen -/

/-- What `$755` is behind a frozen frame: read anew, or as it was. -/
def Sees : Prop := ∀ {n q : Nat} {c c' : Plan.Core}, Him n q c → Frozen c.p.ram → Tick oneOne c 1 c' →
  c'.p.ram 0x755 = c'.p.ram 0x86 - c'.p.ram 0x71C ∨ c'.p.ram 0x755 = c.p.ram 0x755 ∧ (c'.p.ram 9 &&& 1 = 1 ∨ c'.p.ram 9 = c.p.ram 9)

/-- He is dying. -/
structure Dying (c : Plan.Core) : Prop where
  does : c.p.ram 0x0E = 0xB
  entry : Entry last.Between c
  untouched : Untouched c.p.ram

/-- **A dying Mario** goes on dying, or is down. -/
theorem Dying.next (h : Dying c) (t : Tick oneOne c 1 c') : Dying c' ∨ c'.p.ram 0x0E = 6 := by
  have k : OnMap c' := OnMap.next ⟨h.entry, h.untouched⟩ (by unfold Leaves; rw [h.does]; decide) t
  exact (Area.dying last_fits h.entry h.untouched.timer.toTimed h.untouched.task t k.entry.ram.mem.base.2.1 h.does).imp (fun e => ⟨e, k.entry, k.untouched⟩) id

/-- **A frame in which he is interrupted and does not move.** -/
theorem Him.lies (V : Sees) (h : Him n q c) (z : Frozen c.p.ram) (hq : q < 1416) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (Dying c' ∨ (∃ n', (n' = n ∨ n' = n + 1) ∧ Him n' (q + 1) c') ∧ Stood c.p.ram c'.p.ram) := by
  have x := h.laid.lies (lying_of (.inl z))
  have mode : c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xA ∨ c.p.ram 0x0E = 0xC := by
    rcases z with z | z | z
    · exact .inl z.1
    · exact .inr (.inr z.1)
    · exact .inr (.inl z.1)
  have ne {v : UInt8} (hv : v ≠ 9 ∧ v ≠ 0xA ∧ v ≠ 0xC) : c.p.ram 0x0E ≠ v := fun e => by
    rcases mode with k | k | k <;> rw [k] at e <;> subst e <;> exact absurd hv (by decide)
  have lv : ¬ Leaves c.p.ram := by unfold Leaves; exact fun k => k.elim (ne (by decide)) (·.elim (ne (by decide)) (ne (by decide)))
  have R : Roaming 1015 n q c := ⟨h.roamed, (roam_or_leaves h.roamed.entry.ram).resolve_left lv⟩
  have hn := h.roamed.clock
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, _, _, k⟩ := x.2 m c' t
  obtain ⟨n', hn', R', _⟩ := R.next (by omega) t
  have play := R'.entry.ram.mem.base.2.1
  have S := Steer.late_frozen h.roamed.entry h.untouched.timer.toTimed h.untouched.task t play (h.hundred (by omega)) z
  have T := h.timed (ne (by decide)) (ne (by decide)) t play
  refine ⟨rfl, ?_⟩
  rcases k with ⟨e, _⟩ | ⟨L, _, _⟩
  · exact .inl ⟨e, (OnMap.next ⟨h.entry, h.untouched⟩ lv t).entry, T.1⟩
  · exact .inr ⟨⟨n', hn', R', L, S.aloft h.aloft, S.rove h.rove, h.high.congr fun i hi => S.cells i (by revert i; decide), Wide.whole_stood h.wide S (V h z t) (by decide), T.1, T.2⟩, S⟩

#print axioms Free.far
#print axioms Him.lies
end Smb.Level.Surface.Common

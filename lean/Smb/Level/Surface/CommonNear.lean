import Smb.Level.Surface.Common
import Smb.Level.Surface.EdgeArc
import Smb.Level.Surface.LaidLast
import Smb.Level.Surface.GripFrame
import Smb.Level.Surface.BriskEntry
import Smb.Level.Surface.BriskFar
import Smb.Level.Surface.FreshTick

/-!
# The common class by the pole, in normal control

`Way n r`: what is carried besides `Him` for the last stretch: his arc (`Arcs.Arc`), the gravities (`Pulled`), and from pixel 3009.5 on `Coming` for who has jumped; for who has not, `Arcs.Drifting`; that he is in front of the pole (`mast`: pixel 3162), and that the scroll is
not locked. `Path n q c` is `Free` with it.

`Path.near`: a tick from `Path` between pixel 3009.5 and 3162 ends in `Path`, or something has interrupted him, or he is in a pipe or a hole, or he holds the pole. The facts of the map are asked for by name (`Charted`): they
have to follow from `Laid` and from where the screen stands.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Rove FitW FitE NextR Rims Shoved Coming Pulled Cleared Ground)
open Smb.Level.Surface.Arcs (Arc Hills)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Soon

variable {n q m : Nat} {c c' : Plan.Core} {r r' : Ram}

/-! ## The map -/

/-- **What the map says of the columns from the stairs to the pole**, for whoever is on the screen in front of the pole. -/
structure Charted (r : Ram) : Prop where
  /-- The columns 196 to 200, from where a frame can take him there. -/
  ground : 802176 ≤ placeR r → Ground r
  /-- The pole has no gap. -/
  whole : 807296 ≤ placeR r → Steer.Whole r
  hills : Hills r
  cleared : Cleared r
  /-- No brick over the last stairs. -/
  lintel : Arcs.Lintel r
  ways : 770432 ≤ placeR r → ∀ q : Ram, (∀ a ∈ Falling.restRows, q a = r a) → placeR r ≤ placeR q + 640 → placeR q ≤ placeR r + 640 → Falling.Overhead q ∧ Falling.Soled q

/-! ## The class -/

/-- **What is carried for the last stretch.** -/
structure Way (n : Nat) (r : Ram) : Prop where
  arc : Arc n r
  pulled : Pulled r
  /-- Who has jumped. -/
  coming : 770432 ≤ placeR r → Steer.Jumped r → Coming r
  /-- Who has not jumped since the exit pipe. -/
  drift : Steer.Fresh r → Arcs.Drifting n r
  ahead : Steer.Ahead r
  shoved : Shoved r
  left : placeR r < 809472
  /-- Nobody has touched the pole. -/
  lock : r 0x723 = 0

/-- In normal control, with it. -/
structure Path (n q : Nat) (c : Plan.Core) : Prop extends Free n q c where
  way : Way n c.p.ram

/-- **`Brisk`**, whether he has jumped or not. -/
theorem Way.brisk (w : Way n r) (hn : n ≤ 401) (V : Rove r) (a : Falling.Airy r) (one : r 0xB5 = 1) (lo : 804736 ≤ placeR r) : FrontOf.Brisk (footOf r) :=
  w.pulled.elim (fun j => ((w.coming (by omega) j).comes one lo w.left).brisk_far (V.inv one a (by omega)).2 lo) fun f => (w.drift f).brisk (by omega) V a lo one

theorem Free.fitE (h : Free n q c) (g : 802176 ≤ placeR c.p.ram → Ground c.p.ram) : FitE c.p.ram :=
  .of_whole h.wide h.aloft.toAiry h.rove.grounded h.rove.page (fun z => UInt8.le_trans (by decide) (h.high.top z)) g

/-- **What a tick from normal control into normal control does to his place and to the screen.** -/
theorem Path.sights (h : Path n q c) (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  obtain ⟨e8r, z7, z⟩ := h.play
  have W := h.wide
  have hs := W.high
  have e := screen_left c.p.ram
  by_cases hi : placeR c.p.ram < 807040
  · rcases h.laid.ride with ⟨g, a, b⟩ | g
    · exact Wide.walk_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) a b (by omega) t
    · exact Wide.near_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) g.low (by omega) t
  · have left := h.way.left
    obtain ⟨_, x⟩ := Grip.last_whole (p := 3162) (by decide) h.entry W e8r z7 z h.way.lock h.untouched.task (by omega) (h.laid.far W (by show 807040 ≤ _; omega))
    rcases (x m c' t).2.2 with ⟨_, _, g⟩ | g
    · cases g with
      | still s _ _ _ => exact .inl s
      | move s _ _ _ _ => exact .inr s
    · have k := g.engine
      rw [e8] at k
      exact absurd k (by decide)

/-- **How a tick ends.** -/
inductive Goal (n q : Nat) (c c' : Plan.Core) : Prop
  | on (h : ∃ n', (n' = n ∨ n' = n + 1) ∧ Path n' (q + 1) c')
  | hurt (herd : Roamed 1015 (n + 1) (q + 1) c') (out : Hits.Out c'.p.ram)
  | leaves (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  | grabs (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5)

/-- `Laid` and the screen behind a tick from normal control into normal control, short of pixel 3162. -/
theorem Path.lands (N : OpenedNext) (D : OpenedDry) (h : Path n q c) (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) (left : placeR c'.p.ram < 809472) :
    Laid c' ∧ Wide.Whole 3162 c'.p.ram := by
  by_cases hi : placeR c.p.ram < 807040
  · obtain ⟨_, _, _, L⟩ := (h.laid.goes_whole h.fit h.wide (by decide) h.play hi).2 m c' t
    refine ⟨?_, h.whole hi t (by omega)⟩
    rcases L with (e | e) | e | L
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e.1 (by decide)
    · exact L.1
  · have H : Heading c := ⟨h.laid, h.wide, h.untouched, h.play.mode, h.play.freeze, h.play.size, h.way.lock, h.fit.upright, by show _ < (3162 * 256 : Int); have := h.way.left; omega⟩
    exact ((Laid.ends (fun E W a b c d e f g => Grip.last_on E W a b c d e f g) N D H (by show 807040 ≤ _; omega)).2 m c' t).2.2.2.2.2 e8 (by show _ < (3162 * 256 : Int); omega)

/-- **Asked for of a tick that ends with one who has not jumped**: a stomp leaves him low enough. -/
def Freshly (c : Plan.Core) : Prop := ∀ c' : Plan.Core, Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → Steer.Fresh c'.p.ram → Arcs.Tall c'.p.ram

private theorem way_cells : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x6D, 0x86, 0x400] : List UInt16), i ∈ Steer.cells := by native_decide

/-- **One tick by the pole**, from pixel 3009.5 to 3162. -/
theorem Path.near (N : OpenedNext) (D : OpenedDry) (h : Path n q c) (hn : n ≤ 401) (lo : 770432 ≤ placeR c.p.ram) (k : Charted c.p.ram) (F : Freshly c) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Goal n q c c' := by
  have w := h.way
  have K : Steer.Comer c.p.ram := w.pulled.imp (w.coming lo) fun f => ⟨f.1, fun z => (w.drift f).nears h.aloft.toAiry z (by omega)⟩
  have x := Arcs.edge_arcs hn h.roamed.entry h.sound (h.fitE k.ground) h.roamed.herd h.rove K w.shoved w.ahead k.cleared w.arc k.hills lo w.left (k.ways lo) k.whole
    fun near one => w.brisk hn h.rove h.aloft.toAiry one (by omega)
  have hq := h.roamed.clock
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, E, e, on⟩ := x.2 m c' t
  have T := h.timed (by rw [h.play.mode]; decide) (by rw [h.play.mode]; decide) t E.ram.mem.base.2.1
  refine ⟨rfl, ?_⟩
  -- in normal control again
  have go {n' : Nat} (nn : n' = n ∨ n' = n + 1) (s : Falling.Sound c'.p.ram) (H : Herd n' n' c'.p.ram) (A : Arc n' c'.p.ram)
      (Dr : Steer.Fresh c'.p.ram → Arcs.Drifting n' c'.p.ram) : Goal n q c c' := by
    have e8 := s.play.mode
    obtain ⟨left, a, v, K, _⟩ := on e8
    obtain ⟨L, W⟩ := h.lands N D t e8 left
    have S := h.sights t e8
    have P := Steer.pulled_tick (by omega) h.roamed.entry h.sound h.roamed.herd 1 c' t e8
    refine .on ⟨n', nn, ⟨⟨⟨⟨by omega, E, H⟩, L, s.aloft, v, A.high, W, T.1, T.2⟩, s.play, s.quiet⟩, A, P.pulled w.pulled, fun _ => K, Dr, a, ?_, left, ?_⟩⟩
    · exact S.elim (fun s => w.shoved.drift s.still.drift) fun s => Steer.shoved_step (by decide) h.wide s h.play.size h.play.mode
    · rcases S with s | s
      · exact s.lock.trans w.lock
      · exact s.lock.elim (·.trans w.lock) fun k => absurd k.2 (by have := v.page; revert this; generalize c'.p.ram 0xB5 = u; intro a b; exact absurd (UInt8.le_trans b a) (by decide))
  have arcs (e8 : c'.p.ram 0x0E = 8) (H : Herd (n + 1) (n + 1) c'.p.ram) : Arc (n + 1) c'.p.ram := (on e8).2.2.2.2.elim (fun k => k.2.wait) (·.2)
  have dr (s : Falling.Sound c'.p.ram) (v : Rove c'.p.ram) (f : Steer.Fresh c'.p.ram) : Arcs.Drifting (n + 1) c'.p.ram := by
    exact (Arcs.fresh_tick hn h.roamed.entry h.sound (h.fitE k.ground) h.roamed.herd w.arc k.hills k.cleared k.ground k.lintel (by have := w.left; omega) w.pulled w.drift 1 c' t s.play.mode v
      s.aloft.toAiry (F c' t s.play.mode f) f).2.elim (fun k => k.2.wait) id
  rcases e with e | e
  · cases e with
    | paused s v same _ =>
      exact go (.inl rfl) s (h.roamed.herd.same fun a ha => same a (foe_cells a ha)) (w.arc.same fun i hi => same i (way_cells i hi))
        fun f => (w.drift (by unfold Steer.Fresh at f ⊢; rwa [same 0x709 (way_cells _ (by decide)), same 0x70A (way_cells _ (by decide))] at f)).same fun i hi => same i (way_cells i hi)
    | goes s v H _ _ _ => exact go (.inr rfl) s H (arcs s.play.mode H) (dr s v)
    | hurt H o => exact .hurt ⟨by omega, E, H⟩ o
    | leaves _ d => exact .leaves d
    | grabs _ d _ => exact .grabs d
  · exact go (.inr rfl) e.sound e.herd (arcs e.sound.play.mode e.herd) (dr e.sound e.rove)

#print axioms Path.near
end Smb.Level.Surface.Common

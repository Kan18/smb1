import Smb.Level.Surface.CommonNear
import Smb.Level.Surface.ArcStart

/-!
# The common class, in normal control, from the exit pipe to the pole

`Risen.path`: it holds when he comes out of the exit pipe. `Path.far`: a tick left of pixel 3009.5 keeps it. `Path.next`: a tick from anywhere in front of the pole.
Asked for by name: `Charts` (the map between the stairs and the pole), `tall` (of who has not jumped yet: how low a stomp leaves him), `OpenedNext` and `OpenedDry` (the sheets of the map).
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Steer (Rove FitW FitE NextF Rims Shoved Coming Pulled)
open Smb.Level.Surface.Arcs (Arc)
open Smb.Level.Surface.Soon

variable {n q m : Nat} {c c' : Plan.Core} {r : Ram} {Set : Plan.Core → Prop}

/-- All that is asked of the level. `Set` is whatever else is carried with `Path`. -/
structure Given (q : Nat) (Set : Plan.Core → Prop) : Prop where
  /-- The map between the stairs and the pole. -/
  charts : ∀ {n c}, Set c → Path n q c → Charted c.p.ram
  /-- **Who has not jumped yet**: while he has the speed of a stomp he is at `$CE` = `$4A` or lower down. -/
  tall : ∀ {n c c'}, Set c → Path n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → Steer.Fresh c'.p.ram → Arcs.Tall c'.p.ram
  opened : OpenedNext
  dry : OpenedDry

theorem Given.freshly (G : Given q Set) (s : Set c) (h : Path n q c) : Freshly c := fun _ t e f => G.tall s h t e f

theorem ahead_far (h : placeR r < 807296) : Steer.Ahead r := ⟨fun _ _ k => by omega, fun _ k => by have : placeR r = (footOf r).p := rfl; omega⟩

theorem _root_.Smb.Level.Room.Risen.path (hq : 1015 ≤ q) (l : 3500 ≤ Play.left c.p.ram) (h : Risen c) : Path 0 q c := by
  have p := h.place
  have W := h.wide (p := 3162) (by decide)
  refine ⟨h.free hq l, ⟨Smb.Level.Surface.Arcs.arc_risen h, h.pulled, fun k => by omega, fun _ => .starts ?_ (by omega), ahead_far (by omega), .start ?_, by omega, ?_⟩⟩
  · have v := h.is (a := 0x9F) (v := 0) (by simp)
    have := Arcs.fast_up (q := c.p.ram) (a := 0xFE) (.inr (by rw [v]; decide)) (by decide)
    rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega
  · have d : Wide.dist c.p.ram = 56 := by
      have l := h.is (a := 0x71A) (v := 0x0A) (by simp)
      have l' := h.is (a := 0x71C) (v := 0) (by simp)
      unfold Wide.dist Push.px
      rw [h.is (a := 0x6D) (v := 0x0A) (by simp), h.is (a := 0x86) (v := 0x38) (by simp)]
      simp only [Smb.Bound.SpeedLink.HC.L, Smb.Bound.SpeedLink.hc, l, l']; decide
    omega
  · exact h.fits.byte (by native_decide)

/-- **One tick left of pixel 3009.5.** -/
theorem Path.far (G : Given q Set) (s : Set c) (h : Path n q c) (hn : n ≤ 401) (hi : placeR c.p.ram < 770432) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Goal n q c c' := by
  have w := h.way
  have x := h.toFree.far (by omega) hi
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, e⟩ := x.2 m c' t
  refine ⟨rfl, ?_⟩
  cases e with
  | hurt H o => exact .hurt H o
  | leaves d => exact .leaves d
  | free k =>
    obtain ⟨n', nn, F⟩ := k
    have e8 := F.play.mode
    have T := Arcs.edge_arc_tick (by omega) h.roamed.entry h.sound (h.fitE fun k => by omega) h.roamed.herd w.arc (G.charts s h).hills (by omega) 1 c' t e8
    have near : placeR c'.p.ram ≤ placeR c.p.ram + 767 := by
      cases T with
      | paused same => rw [Steer.place_same (Steer.of_all same).alike.2]; omega
      | goes _ g _ => exact g.elim (by omega) fun g => g.most
    have A : Arc (n + 1) c'.p.ram := by
      cases T with
      | paused same => exact (w.arc.same fun i hi => same i (Steer.all_cell (by revert i; decide))).wait
      | goes a _ _ => exact a
    have hq := h.roamed.clock
    have P := Steer.comes_behind (by omega) h.roamed.entry h.sound h.roamed.herd w.pulled t F.sound F.rove (by omega)
    have S := h.sights t e8
    have k := G.charts s h
    have Dr (f : Steer.Fresh c'.p.ram) : Arcs.Drifting (n + 1) c'.p.ram :=
      (Arcs.fresh_tick hn h.roamed.entry h.sound (h.fitE k.ground) h.roamed.herd w.arc k.hills k.cleared k.ground k.lintel (by omega) w.pulled w.drift 1 c' t e8 F.rove F.sound.aloft.toAiry
        (G.tall s h t e8 f) f).2.elim (fun k => k.2.wait) id
    refine .on ⟨n + 1, .inr rfl, ⟨{ F.toHim with roamed := ⟨by omega, F.roamed.entry, F.roamed.herd.mono (by omega)⟩ }, F.play, F.quiet⟩, ⟨A, P.1, fun k j => P.2.2.elim id fun f => absurd j (Arcs.fresh_not_jumped f), Dr, ahead_far (by omega), ?_, by omega, ?_⟩⟩
    · exact S.elim (fun s => w.shoved.drift s.still.drift) fun s => Steer.shoved_step (by decide) h.wide s h.play.size h.play.mode
    · rcases S with s | s
      · exact s.lock.trans w.lock
      · exact s.lock.elim (·.trans w.lock) fun k => absurd k.2 (by have := F.rove.page; revert this; generalize c'.p.ram 0xB5 = u; intro a b; exact absurd (UInt8.le_trans b a) (by decide))

/-- **One tick in front of the pole**, from the exit pipe on. -/
theorem Path.next (G : Given q Set) (s : Set c) (h : Path n q c) (hn : n ≤ 401) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Goal n q c c' :=
  (Int.lt_or_le (placeR c.p.ram) 770432).elim (h.far G s hn) fun lo => h.near G.opened G.dry hn lo (G.charts s h) (G.freshly s h)

#print axioms Path.next
end Smb.Level.Surface.Common

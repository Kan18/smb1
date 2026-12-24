import Smb.Level.Surface.StrollLow
import Smb.Level.Surface.StrollDoor
import Smb.Level.Surface.NinthLow

/-!
# From a low grab on the pole's left side to the door, at any screen edge from `$B7C` and any size

`low_near_door`: 124 moves of `$77F`, 48 on the pole and 76 from its foot. `low_fair_door`: 125 if the edge is `$B80` or further right and `FairHold` holds behind the grab: no frame on the pole changes `$45`, `$400`
or `$700`, and from the foot it is then 77.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Soon (FairHold)

variable {c : Plan.Core}

theorem LowAny.dirs (h : LowAny c) : c.p.ram 0x45 ∈ Home.dirs := by
  have d := h.dir
  revert d; generalize c.p.ram 0x45 = u
  exact (by decide : ∀ v ∈ ([0, 1, 2, 3] : List UInt8), v ∈ Home.dirs) u

/-- **Any screen from which he comes off the pole at pixel `$C6B`**: its left edge from `$B7C` to `$C49`. -/
structure LowNear (c : Plan.Core) : Prop where
  grab : LowAny c
  edge : (hc c.p.ram).R = (hc c.p.ram).L + 255
  screen : 0xB7C ≤ (hc c.p.ram).L ∧ (hc c.p.ram).L ≤ 0xC49

theorem LowSeen.close (h : LowSeen c) : LowNear c := ⟨h.grab, h.edge, UInt16.le_trans (by decide) h.screen.1, h.screen.2⟩

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

/-- **The start of the frames on the pole**, with 48 moves to go. -/
theorem LowNear.top (h : LowNear c) : PoleTop 0xA0 c.p.ram c ∧ togo c.p.ram = 48 := by
  have g := h.grab
  refine ⟨⟨g.entry, g.aligned, g.untouched, g.up, one_of g.auto (by simp),
    ⟨one_of g.auto (by simp), one_of g.auto (by simp), g.body, ⟨(0x59, 1), by decide, g.place, g.face⟩, g.tall, by rw [g.wait]; decide,
      ⟨g.run, fun t => by rw [g.place] at t; exact absurd t (by decide)⟩, h.edge, h.screen, g.world, g.sky⟩, ?_, fun _ _ => rfl⟩, ?_⟩
  · unfold settled; rw [ite_eq_right (UInt8.not_lt.2 g.height.1)]
  · unfold togo; rw [g.place, g.wait]; decide
end

/-- To the foot, and from there by a leg that knows what the pole has kept. -/
theorem LowNear.leg {G : Plan.Core → Prop} {T N E k q : Nat} (h : LowNear c) (h2 : k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    (F : Leg oneOne 1910 (fun q c' => PoleFoot 0xA0 c.p.ram c' ∧ k ≤ count c'.p.ram ∧ Phased (N + 48) E q c'.p.ram)
      fun q c' => (Unit.Door c' ∧ G c') ∧ k ≤ count c'.p.ram ∧ Phased (N + 48 + T) E q c'.p.ram) :
    ∀ q' c', Until oneOne (fun q c' => Unit.Door c' ∧ k ≤ count c'.p.ram ∧ Phased (N + (48 + T)) E q c'.p.ram) q c q' c' → q' < 1910 →
      (q' = q ∨ ¬ (Unit.Door c' ∧ k ≤ count c'.p.ram ∧ Phased (N + (48 + T)) E q' c'.p.ram)) → Safe oneOne c' := by
  obtain ⟨t, g⟩ := h.top
  have a := (cling_leg 0xA0 c.p.ram 48 N E k).mono (fun _ _ h => h) (E' := fun q c' => (PoleFoot 0xA0 c.p.ram c' ∧ k ≤ count c'.p.ram ∧ Phased (N + 48) E q c'.p.ram) ∨
    (Unit.Door c' ∧ k ≤ count c'.p.ram ∧ Phased (N + (48 + T)) E q c'.p.ram)) fun _ _ _ h => .inl h
  have b := F.mono (fun _ _ h => h) (E' := fun q c' => Unit.Door c' ∧ k ≤ count c'.p.ram ∧ Phased (N + (48 + T)) E q c'.p.ram)
    fun _ _ _ h => ⟨h.1.1, h.2.1, h.2.2.mono (by omega) (by omega)⟩
  exact (a.comp b) q c ⟨⟨t, by omega⟩, h2⟩

/-- **From a low grab to the door: 124 moves of `$77F`**, at any screen edge from `$B7C` on. -/
theorem low_near_door (N E m : Nat) : Leg oneOne 1910 (fun q c => LowNear c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 124) E q c.p.ram := by
  rintro q c ⟨h, h2⟩
  exact h.leg (T := 76) h2 ((foot_leg_ground (N + 48) E m).mono (fun _ _ x => ⟨⟨_, x.1, h.screen.2, h.grab.dirs⟩, x.2⟩) fun _ _ _ x => x)

/-- The same from `$B80` on. -/
theorem low_seen_door (N E m : Nat) : Leg oneOne 1910 (fun q c => LowSeen c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 124) E q c.p.ram := (low_near_door N E m).mono (fun _ _ ⟨h, h2⟩ => ⟨h.close, h2⟩) fun _ _ _ h => h

/-- **125 if `FairHold` holds behind the grab.** -/
theorem low_fair_door (N E m : Nat) : Leg oneOne 1910 (fun q c => (LowSeen c ∧ FairHold c.p.ram) ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 125) E q c.p.ram := by
  rintro q c ⟨⟨h, f⟩, h2⟩
  exact h.close.leg (T := 77) h2 ((foot_leg_late (N + 48) E m).mono (fun _ _ x => ⟨⟨_, x.1, h.screen, h.grab.dirs, f⟩, x.2⟩) fun _ _ _ x => x)

#print axioms low_near_door
#print axioms low_seen_door
#print axioms low_fair_door
end Smb.Level.Surface.Home

import Smb.Level.Surface.StrollHeldFrame
import Smb.Level.Surface.StrollPoleLeg

/-!
# Low grabs on the pole's left side, at any screen edge from `$B80`, or from `$B6B` to `$B7B`

`LowAny`: behind the frame of the grab, `$0E` = 5 already, at pixel `$C59` and `$789` = `$18`; of any size, with any `$45`. Nothing is said of the screen. With its left edge
from `$B80` to `$C49` (`LowSeen`) he is at the foot of the pole 48 moves of `$77F` later at the earliest (`low_any_leg`). With the edge from `$B6B` to `$B7B` (`LowStuck`) the
screen holds him there, for any number of moves (`low_stuck_leg`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

/-- **Behind the frame of a low grab on the left**, at any screen. -/
structure LowAny (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  /-- `$0E` = 5, and `$70B`, `$746`, `$747` are 0. -/
  auto : Known autos c.p.ram
  world : World c.p.ram
  /-- Rows 0 to 7 of the columns 196 to 204; `world` has the rest of the map. -/
  sky : Known clearSky c.p.ram
  climbs : c.p.ram 0x1D = 3
  rest : c.p.ram 0x57 = 0 ∧ c.p.ram 0x705 = 0
  page : c.p.ram 0x6D = 0x0C
  place : c.p.ram 0x86 = 0x59
  face : c.p.ram 0x33 = 1
  one : c.p.ram 0xB5 = 1
  height : 0xA0 ≤ c.p.ram 0xCE ∧ c.p.ram 0xCE ≤ 0xA4
  wait : c.p.ram 0x789 = 0x18
  run : c.p.ram 0x783 ≤ 0x18
  hold : c.p.ram 0x490 = 0xFD ∨ c.p.ram 0x490 = 0xFF
  lock : c.p.ram 0x723 ∈ locks
  area : c.p.ram 0x74E = 1
  dir : c.p.ram 0x45 ∈ ([0, 1, 2, 3] : List UInt8)

/-- The screen's left edge from `$B80` to `$C49`. -/
structure LowSeen (c : Plan.Core) : Prop where
  grab : LowAny c
  edge : (hc c.p.ram).R = (hc c.p.ram).L + 255
  screen : 0xB80 ≤ (hc c.p.ram).L ∧ (hc c.p.ram).L ≤ 0xC49

/-- The screen's left edge from `$B6B` to `$B7B`. -/
structure LowStuck (c : Plan.Core) : Prop where
  grab : LowAny c
  edge : (hc c.p.ram).R = (hc c.p.ram).L + 255
  screen : 0xB6B ≤ (hc c.p.ram).L ∧ (hc c.p.ram).L ≤ 0xB7B

variable {c : Plan.Core}

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

theorem LowAny.body (h : LowAny c) : Known clingHis c.p.ram := fun d hd => by
  simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem h.climbs
  · exact one_mem h.rest.1
  · exact one_mem h.rest.2
  · exact one_mem h.page
  · exact one_mem h.one
  · rcases h.hold with f | f <;> (dsimp only; rw [f]; decide)
  · exact one_mem (one_of h.auto (by simp))
  · simpa [VS.mem] using h.lock
  · exact one_mem h.area

theorem LowAny.tall (h : LowAny c) : 0x45 ≤ c.p.ram 0xCE ∧ c.p.ram 0xCE ≤ 0xA4 := ⟨UInt8.le_trans (by decide) h.height.1, h.height.2⟩

/-- **The start of the frames on the pole**, with 48 moves to go. -/
theorem LowSeen.top (h : LowSeen c) : PoleTop 0xA0 c.p.ram c ∧ togo c.p.ram = 48 := by
  have g := h.grab
  refine ⟨⟨g.entry, g.aligned, g.untouched, g.up, one_of g.auto (by simp),
    ⟨one_of g.auto (by simp), one_of g.auto (by simp), g.body, ⟨(0x59, 1), by decide, g.place, g.face⟩, g.tall, by rw [g.wait]; decide,
      ⟨g.run, fun t => by rw [g.place] at t; exact absurd t (by decide)⟩, h.edge, ⟨UInt16.le_trans (by decide) h.screen.1, h.screen.2⟩, g.world, g.sky⟩, ?_, fun _ _ => rfl⟩, ?_⟩
  · unfold settled; rw [ite_eq_right (UInt8.not_lt.2 g.height.1)]
  · unfold togo; rw [g.place, g.wait]; decide

/-- **From a low grab to the foot of the pole: 48 moves of `$77F`**, with any screen edge from `$B80` on. The last two parts are what the walk asks of the start. -/
theorem low_any_leg (N E k : Nat) :
    Leg oneOne 1910 (fun q c => LowSeen c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (∃ s, PoleFoot 0xA0 s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ ([0, 1, 2, 3] : List UInt8)) ∧ k ≤ count c.p.ram ∧ Phased (N + 48) E q c.p.ram := by
  rintro q c ⟨h, h2⟩
  obtain ⟨t, g⟩ := h.top
  exact (cling_leg _ c.p.ram 48 N E k).mono (fun _ _ h => h) (fun _ _ _ x => ⟨⟨c.p.ram, x.1, h.screen.2, h.grab.dir⟩, x.2⟩) q c ⟨⟨t, by omega⟩, h2⟩

/-- **A low grab with the screen's left edge from `$B6B` to `$B7B`**: he is held at the pole. -/
theorem LowStuck.held (h : LowStuck c) : ∃ l, HeldAt l c := by
  have g := h.grab
  obtain ⟨l, hl, e⟩ := held_edges h.edge h.screen.1 h.screen.2
  exact ⟨l, g.entry, g.aligned, g.untouched, g.up, one_of g.auto (by simp), one_of g.auto (by simp), one_of g.auto (by simp), g.page, g.one, one_of g.auto (by simp), g.area, g.lock,
    ⟨hl, e⟩, g.tall, by rw [g.wait]; decide, g.world, g.sky, .inl ⟨g.climbs, g.rest, g.hold, (0x59, 1), (far_spots l hl).1, g.place, g.face⟩⟩

/-- **Any number `T` of moves behind such a grab he still hangs there or stands on the block**, with `$0E` = 5 and `$746` = 0. -/
theorem low_stuck_leg (T N E k : Nat) (hT : 1 ≤ T) :
    Leg oneOne 1910 (fun q c => LowStuck c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + T) E q c.p.ram := by
  rintro q c ⟨h, h2⟩
  obtain ⟨l, t⟩ := h.held
  exact (held_leg l T N E k hT).mono (fun _ _ h => h) (fun _ _ _ x => ⟨x.1.door, x.2⟩) q c ⟨t, h2⟩
end

#print axioms low_any_leg
#print axioms low_stuck_leg
end Smb.Level.Surface.Home

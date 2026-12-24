import Smb.Bound.SweepRoomTurn0
import Smb.Bound.SweepRoomTurn1
import Smb.Bound.SweepRoomTurn2
import Smb.Bound.SweepRoomTurn3
import Smb.Bound.SweepRoomKeepLeg

/-!
# The load of the bonus room leaves `$753` alone

`turn_run`: a handler run from a mask of the load does not change `$753`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Level Smb.Level.Pipe Smb.Level.Play

theorem holding_turn (u : UInt8) : Holding leavesTurn fun r => r 0x753 = u := by
  intro _ _ t n hc hs k J
  exact (writes_step hc hs k 0x753 (by decide)).trans J

theorem row_turns {n : Node} (ok : rowTurns n = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits n c.p)
    {k : Nat} {d : Plan.Core} (t : Tick pipeSpec c k d) : d.p.ram 0x753 = c.p.ram 0x753 := by
  simp only [rowTurns, Bool.and_eq_true] at ok
  obtain ⟨⟨ent, still⟩, ok⟩ := ok
  refine pieces_end (E := fun r => r 0x753 = c.p.ram 0x753) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) t
  have start : Fits (between 0x808F plainP n.g) d.p := b.fits fit.glob
  have self : d.p.ram 0x753 = c.p.ram 0x753 := by rw [b.ram]
  split at ok
  · refine (Reach.halt (J := fun r => r 0x753 = c.p.ram 0x753) ok (fun m h => ?_) (holding_turn _) b.here.code b.here.nmiOff start self).bind ?_
    · simp only [Bool.and_eq_true] at h; exact h.1.1.1
    rintro e ⟨codeE, offE, J, m, h, f, _⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, door⟩, calm⟩, next⟩ := h
    rw [falling_door] at door
    obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears codeE offE door
    refine (hear falling_hear hearing.1 hearing.2 h1 h2 h3 h4 h5).bind fun x H => ?_
    have fx := H.fits size f.glob
    exact Reach.here fx.bad (fx.quiet calm) ⟨H.here.code, playing, leavesTurn, 60000, _, _, (fun r => r 0x753 = c.p.ram 0x753), next, fun _ h => h,
      holding_turn _, fx, (H.same 0x753 (by decide) (by decide)).trans J, fun _ _ _ _ J => J⟩
  · refine Reach.here b.here.bad ?_ ⟨b.here.code, steady, leavesTurn, 60000, _, _, (fun r => r 0x753 = c.p.ram 0x753), ok, fun _ h => h, holding_turn _,
      start, self, fun _ _ _ _ J => J⟩
    rw [b.ram]; exact fit.quiet still

theorem base_turns : ∀ r ∈ RoomLoad.base, rowTurns r.2 = true := by
  have part : ∀ i < 8, turnsPart RoomLoad.base i = true := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RoomLoad.turned0
    · exact RoomLoad.turned1
    · exact RoomLoad.turned2
    · exact RoomLoad.turned3
    · exact RoomLoad.turned4
    · exact RoomLoad.turned5
    · exact RoomLoad.turned6
    · exact RoomLoad.turned7
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [base_length] at hi
  refine List.all_eq_true.1 (part (i / 23) (by omega)) _ (List.mem_iff_getElem.2 ⟨i % 23, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop, base_length]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- **A handler run from a mask of the load leaves `$753` alone.** -/
theorem turn_run {v w : UInt8} (hv : v < 2) (hw : w < 3) {j : Nat} {c : Plan.Core} (h : On (fallRows v w) j c) {k : Nat} {d : Plan.Core}
    (t : Tick pipeSpec c k d) : d.p.ram 0x753 = c.p.ram 0x753 := by
  obtain ⟨code, al, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  exact row_turns (base_turns b hb) code al (sized_base hv hw hb fit) t

#print axioms turn_run
end Smb.Bound.Sweep

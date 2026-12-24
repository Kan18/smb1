import Smb.Bound.SweepRisePhase0
import Smb.Bound.SweepRisePhase1
import Smb.Bound.SweepRiseLeg
import Smb.Bound.SweepRoomPhaseLeg

/-!
# `$77F` in a handler run of the load behind the side pipe

`early_moves`: a run from a mask before he rises is one charge, and it moves `$77F`, or it leaves `$77F` and `$09`. As `row_moves`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Level Smb.Level.Pipe Smb.Level.Play

theorem early_checked {r : Ranked} (h : r ∈ unrisen) : earlyPhases r = true := by
  rw [← List.take_append_drop 50 unrisen] at h
  rcases List.mem_append.1 h with h | h
  · exact List.all_eq_true.1 Rise.unrisen0 r h
  · exact List.all_eq_true.1 Rise.unrisen1 r h

theorem early_moves {r : Ranked} (hr : r ∈ unrisen) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p)
    (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    n = 1 ∧ (d.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∨ (d.p.ram 0x77F = c.p.ram 0x77F ∧ d.p.ram 0x09 = c.p.ram 0x09)) := by
  have ok := early_checked hr
  simp only [earlyPhases, Bool.and_eq_true] at ok
  obtain ⟨⟨ent, still⟩, ok⟩ := ok
  have nine : ∀ u, (gAt r.2.g 0x09).mem u = true → u = c.p.ram 0x09 := by
    have a := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 Rise.counted_rows r (List.mem_filter.1 hr).1)).1
    have g : (gAt r.2.g 0x09).mem (c.p.ram 0x09) = true := fit.glob 0x09
    split at a
    · rename_i v e
      intro u k
      rw [e] at g k
      simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at g k
      rw [g, k]
    · cases a
  let E := Turned (fun _ => True) (fun r' => r' 0x09 = c.p.ram 0x09) (c.p.ram 0x77F)
  have last {e : Plan.Core} (h : PastLoop leavesAll (fun _ => true) (fun e => (gAt e.node.g 0x09).sub (gAt r.2.g 0x09)) (c.p.ram 0x77F) e) : Once E e :=
    h.once (fun n h => (Bool.and_eq_true_iff.1 h).1) (fun n h => by simpa using (Bool.and_eq_true_iff.1 h).2) (fun _ _ _ _ => trivial)
      fun m p h f => nine _ (VS.sub_sound h (f.glob 0x09))
  have done : n = 1 ∧ E d.p.ram := by
    refine pieces_once (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) t
    have start := b.fits fit.glob
    have self : d.p.ram 0x77F = c.p.ram 0x77F := by rw [b.ram]
    split at ok
    · refine (Reach.halt (J := fun r => r 0x77F = c.p.ram 0x77F) ok (fun m h => ?_) (holding_77F (fun _ h => h) _) b.here.code b.here.nmiOff start self).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      rintro e ⟨codeE, offE, J, m, h, f, _⟩
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, door⟩, next⟩ := h
      rw [rising_door] at door
      obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears codeE offE door
      refine (hear rising_hear rfl rfl h1 h2 h3 h4 h5).bind fun x H => ?_
      have J' : x.p.ram 0x77F = c.p.ram 0x77F := (H.same 0x77F (by decide) (by decide)).trans J
      refine (phases_go next H.here.code H.here.nmiOff ?_ J' small).mono fun _ => last
      rw [rising_door]; exact H.fits size f.glob
    · exact (phases_go ok b.here.code b.here.nmiOff start self small).mono fun _ => last
  exact ⟨done.1, done.2.imp (fun h => h.1) id⟩

#print axioms early_moves
end Smb.Bound.Sweep

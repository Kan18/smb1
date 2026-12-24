import Smb.Bound.SweepReloadOrder
import Smb.Bound.SweepHear

/-!
# Small facts about one checked handler run

Used by every set of ranked masks (`SweepReloadLeg`, `SweepRoomLeg`).
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

theorem parts_fit {n : Node} {p : Plain} (h : Fits n p) : ∃ x ∈ parts n, Fits x p := by
  unfold parts
  have m := h.glob 0x776
  split
  · exact ⟨n, List.mem_singleton.2 rfl, h⟩
  · rename_i l e
    change (gAt n.g 0x776).mem _ = true at m
    rw [e] at m
    have mem : p.ram 0x776 ∈ l := by simpa [VS.mem] using m
    refine ⟨_, List.mem_map.2 ⟨_, mem, rfl⟩, h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, by simp [Node.view], fun a => ?_, by simp⟩
    refine paint_mem (fun t ht => ?_) fun _ => h.glob a
    simp only [List.mem_singleton, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp [VS.mem]

/-- The state fits a mask of `rows` whose rank is at least `d`. -/
def On (rows : List Ranked) (d : Nat) (c : Plan.Core) : Prop :=
  Code cart c.p ∧ Aligned c ∧ ∃ r ∈ rows, d ≤ r.1 ∧ Fits r.2 c.p

theorem sweeps_check {post : Mark → Bool} {ord : Order} {fuel : Nat} {s : Node} (h : sweeps post ord fuel s = true) :
    Check s fuel ord ∧ ∀ m ∈ results s fuel ord, post m = true := by
  simp only [sweeps, Bool.and_eq_true] at h
  refine ⟨?_, List.all_eq_true.1 h.2⟩
  show passes _ _ _ _ = true
  simp only [passes, Bool.and_eq_true]
  exact h.1

/-- What the prologue needs, from the entry mask. -/
theorem Fits.enter {s : Node} {c : Plan.Core} (h : Fits s c.p) (ok : entryOk s = true) (code : Code cart c.p) (al : Aligned c)
    (q : pipeSpec.out c.p.ram = false) : Enter c := by
  have f := h.frameMask ok
  have p : c.p.regs.p = 0xA5 := (show c.p.regs.p = c.p.ram 0x1FD from al).trans f.saved
  exact ⟨f.pc, f.sp, h.bad, h.i, code, f.ctrl, by rw [p]; decide, q⟩

theorem Begun.fits {r : Ram} {d : Plan.Core} (h : Begun r d) {g : Global} (hg : ∀ a, (gAt g a).mem (r a) = true) :
    Fits (between 0x808F plainP g) d.p :=
  ⟨h.here.pc, h.here.sp, rfl, rfl, rfl, (plainP_mem _).2 h.flags, h.here.i, h.here.bad, by simp [Node.view],
    fun a => by rw [h.ram]; exact hg a, by simp⟩

end Smb.Bound.Sweep

import Smb.Bound.SurfaceTiming
import Smb.Model.Game.RelStepCertified

namespace Smb.Bound.SurfaceTiming
open Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim SpeedLink SpeedPlay

set_option maxRecDepth 12000
attribute [local irreducible] pauseApply

theorem pause_cells (r : Ram) (a b : UInt8) : hc (afterPause r a b) = hc r := by
  let x := (r.set 0x6FC a).set 0x6FD b
  have eq : hc (pauseSt x) = hc (pauseApply x) := by apply hc_frame; intro i hi; rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
  exact eq.trans ((hc_pauseApply x).trans (hc_set_joy r a b))

theorem core_cells (r : Ram) : hc (coreApply r) = hc r := by
  apply hc_frame; intro i hi; rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl

def controlRam (r : Ram) (a b : UInt8) := coreApply (timersApply (afterPause r a b))

theorem normal_row (r t : Ram) (a b : UInt8) (skip : Bool)
    (active : afterPause r a b 0x776 &&& 1 = 0) (spring : controlRam r a b 0x70E = 0)
    (blink : skip = true → r 0x09 &&& 1 = 0)
    (render : hc t = renderHC (hc (preProbe (controlRam r a b))) skip) : Row r t :=
  .controller _ _ skip (pause_cells ..) active (core_cells _) spring blink render

theorem next_charge {w g b u c} (mem : Outcome.next u c ∈ relStep w g b) : c = cost (toRam g) := by
  obtain ⟨⟨a,d⟩,_,h⟩ := List.mem_flatMap.mp mem
  unfold pairStep at h
  rcases List.mem_append.mp h with ex|go
  · split at ex <;> simp_all
  obtain ⟨_,_,out⟩ := List.mem_flatMap.mp go
  obtain ⟨_,_,eq⟩ := List.mem_map.mp out
  exact (Outcome.next.inj eq).2.symm

/-- Every edge is an actual wide game transition. Its horizontal region is
checked on the canonical RAM on both sides. Wall collisions may use HStepK;
an ordinary completion can instead use normal_row on the actual inputs. -/
inductive RegionPath (w : WideRows) : Game → Nat → Game → Prop
  | nil (g) : RegionPath w g 0 g
  | snoc {g u v n c b} (prev : RegionPath w g n u) (edge : Outcome.next v c ∈ relStep w u b)
      (row : Row (toRam u) (toRam v)) (world : leftL (toRam u) < 0xFF00) : RegionPath w g (n+c) v

theorem charged_progress {w g n u} (path : RegionPath w g n u) (inv : J (toRam g)) :
    phi (toRam u) ≤ phi (toRam g) + 640*n ∧ J (toRam u) := by
  induction path with
  | nil => exact ⟨by simp,inv⟩
  | @snoc u v n c b prev edge row world ih =>
    obtain ⟨old,j⟩ := ih
    obtain ⟨inc,new⟩ := row_bound row j world
    have pos : 1 ≤ cost (toRam u) := by unfold cost; split <;> decide
    have ch := next_charge edge
    refine ⟨?_,new⟩
    rw [Nat.mul_add]
    exact Nat.le_trans inc (by rw [← Nat.add_assoc]; exact Nat.add_le_add old (by rw [ch]; omega))

theorem contact_charge {w g n u v c b} (path : RegionPath w g n u) (inv : J (toRam g))
    (start : phi (toRam g) = 10240) (a d : UInt8) (pad : (a,d) ∈ pads (toRam u) b)
    (chosen : Outcome.next v c ∈ pairStep w u a d)
    (active : afterPause (toRam u) a d 0x776 &&& 1 = 0) (spring : controlRam (toRam u) a d 0x70E = 0)
    (world : leftL (toRam u) < 0xFF00) (hit : PoleProbe (preProbe (controlRam (toRam u) a d))) :
    1246 ≤ n+c := by
  obtain ⟨prog,j⟩ := charged_progress path inv
  rw [start] at prog
  have last : phi (preProbe (controlRam (toRam u) a d)) ≤ phi (toRam u) + 640 :=
    final_move (pause_cells (toRam u) a d) active (core_cells _) spring j world
  have floor := probe_floor hit
  have edge : Outcome.next v c ∈ relStep w u b := List.mem_flatMap.mpr ⟨(a,d),pad,chosen⟩
  have ch := next_charge edge
  have pos : 1 ≤ cost (toRam u) := by unfold cost; split <;> decide
  omega

#print axioms contact_charge
end Smb.Bound.SurfaceTiming

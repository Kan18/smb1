import Smb.Bound.SweepDrain

/-!
# Recover a concrete first-control state even after a menu delay

`Until` builds paths by extending at the end. A certificate is read
from the front. This small conversion enforces no earlier controller
entry on precisely the same sequence of actual ticks.
-/
namespace Smb.Bound.Sweep
open Smb.Plan Smb.Level Smb.Level.Pipe

def playable : Cls := fun _ c => control c.p.ram

inductive BeforeControl (S : Spec) : Plan.Core → Nat → Plan.Core → Prop
  | nil {c} : BeforeControl S c 0 c
  | cons {c d e p k} : NotControllable c → Tick S c p d → BeforeControl S d k e →
      BeforeControl S c (p+k) e

theorem BeforeControl.append {S c d e k p} (h : BeforeControl S c k d)
    (no : NotControllable d) (t : Tick S d p e) : BeforeControl S c (k+p) e := by
  induction h with
  | nil => simpa using (BeforeControl.cons no t (.nil))
  | cons a b _ ih => rw [Nat.add_assoc]; exact .cons a b (ih no t)

theorem BeforeControl.of_until {S c d k}
    (start : NotControllable c) (h : Until S playable 0 c k d) : BeforeControl S c k d := by
  suffices BeforeControl S c k d ∧ (k = 0 → NotControllable d) from this.1
  induction h with
  | start => exact ⟨.nil,fun _ => start⟩
  | tick _ no t ih =>
    have pos := t.pos
    exact ⟨ih.1.append (no.elim ih.2 id) t,fun eq => by omega⟩

theorem BeforeControl.transfer {S} {E : Cls} {v T c d k offset n}
    (h : BeforeControl S c k d) (hit : control d.p.ram)
    (terminal : ∀ q x, E q x → control x.p.ram)
    (within : offset+k < T) (credit : T+1 ≤ offset+n) (route : Route S E v T n c) :
    E (offset+k) d := by
  induction h generalizing offset n with
  | nil =>
    match n with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at route
      exact (route.resolve_right fun z => z.1 hit) _ (by omega)
  | @cons c d e p k no t _ ih =>
    have price := t.pos
    match n with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at route
      have step := route.resolve_left fun z => no (terminal offset c (z offset (by omega)))
      rw [← Nat.add_assoc]
      rcases step.2.2 _ _ t with a | ⟨two,b⟩
      · exact ih hit (by omega) (by omega) a
      · exact ih hit (by omega) (by omega) b

theorem Passage.first {E v T c d k}
    (p : Passage E initialLayer v T T)
    (terminal : ∀ q x, E q x → control x.p.ram)
    (boot : Boot.Start c) (no : NotControllable c)
    (path : Until pipeSpec playable 0 c k d) (hit : control d.p.ram) (early : k < T) :
    E k d := by
  have entry := (p pipeSpec (fun _ z => z)).1 c (boot_seed boot).2
  have x := (BeforeControl.of_until no path).transfer hit terminal
    (offset := 0) (by omega) (by omega) entry
  simpa only [Nat.zero_add] using x

#print axioms Passage.first
end Smb.Bound.Sweep

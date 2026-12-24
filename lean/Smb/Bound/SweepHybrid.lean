import Smb.Bound.SweepFirst
import Smb.Bound.SweepOrbit

/-!
# Switch from a bounded sweep to a time-independent invariant

This is useful when only a short early window needs cycle precision.
The timed proof can release a row either directly to gameplay or to an
indefinitely repeatable pre-game closure. Both joins deliver the same
physical first-control facts, and both keep the original charge.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

def Arrived (start : Nat) (A : Claim) : Cls := fun q c => start ≤ q ∧ A c

def Hybrid (start : Nat) (A : Claim) (rows : List Node) : Cls :=
  fun q c => Stay rows start q c ∨ Arrived start A q c

theorem BeforeControl.release {S} {E F : Cls} {v T c d k offset n}
    (h : BeforeControl S c k d) (hit : control d.p.ram)
    (follow : ∀ q x, E q x → ∀ p y, BeforeControl S x p y → control y.p.ram → F (q+p) y)
    (within : offset+k < T) (credit : T+1 ≤ offset+n) (route : Route S E v T n c) :
    F (offset+k) d := by
  induction h generalizing offset n with
  | nil =>
    match n with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at route
      exact follow _ _ ((route.resolve_right fun z => z.1 hit) offset (by omega)) _ _ .nil hit
  | @cons c d e p k no t tail ih =>
    have price := t.pos
    match n with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at route
      rcases route with release | step
      · exact follow _ _ (release offset (by omega)) _ _ (.cons no t tail) hit
      rw [← Nat.add_assoc]
      rcases step.2.2 _ _ t with a | ⟨two,b⟩
      · exact ih hit (by omega) (by omega) a
      · exact ih hit (by omega) (by omega) b

theorem BeforeControl.final {S x k d} {A : Claim}
    (h : BeforeControl S x k d) (hit : control d.p.ram)
    (terminal : ∀ c, A c → control c.p.ram) (a : A x) : A d := by
  cases h with
  | nil => exact a
  | cons no _ _ => exact (no (terminal _ a)).elim

theorem Trapped.first {S c d k} {A : Claim} {rows}
    (closedHere : Trapped A rows rows)
    (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    (idle : rows.all preControl = true)
    (terminal : ∀ x, A x → control x.p.ram)
    (path : BeforeControl S c k d) (hit : control d.p.ram)
    (atStart : Admitted rows c) : A d := by
  induction path with
  | nil =>
    obtain ⟨_,_,s,hs,fit⟩ := atStart
    exact (preControl_sound _ _ fit (List.all_eq_true.mp idle s hs) hit).elim
  | cons no t tail ih =>
    rcases (closedHere S out _ atStart).2 _ _ t with a | a
    · exact ih hit a
    · exact tail.final hit terminal a

theorem Passage.first_hybrid {rows A start v T c d k}
    (p : Passage (Hybrid start A rows) initialLayer v T T)
    (closedHere : Trapped A rows rows)
    (idle : rows.all preControl = true)
    (terminal : ∀ x, A x → control x.p.ram)
    (boot : Boot.Start c) (no : NotControllable c)
    (path : Until pipeSpec playable 0 c k d) (hit : control d.p.ram) (early : k < T) :
    Arrived start A k d := by
  have entry := (p pipeSpec (fun _ z => z)).1 c (boot_seed boot).2
  have proceed : ∀ q x, Hybrid start A rows q x →
      ∀ n y, BeforeControl pipeSpec x n y → control y.p.ram → Arrived start A (q+n) y := by
    rintro q x (⟨b,e⟩ | ⟨b,e⟩) n y h yes
    · exact ⟨by omega,closedHere.first (fun _ z => z) idle terminal h yes e⟩
    · exact ⟨by omega,h.final yes terminal e⟩
  have x := (BeforeControl.of_until no path).release hit proceed
    (offset := 0) (by omega) (by omega) entry
  simpa only [Nat.zero_add] using x

theorem Passage.hybrid_leg {rows A start v T}
    (p : Passage (Hybrid start A rows) initialLayer v T T)
    (closedHere : Trapped A rows rows) (positive : 0 < start)
    (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) :
    Leg S T (Seed initialLayer) (Arrived start A) := by
  have outside : ∀ x, Seed initialLayer 0 x → ¬ Hybrid start A rows 0 x := by
    rintro x _ (⟨le,_⟩|⟨le,_⟩) <;> omega
  refine Leg.comp (B := Stay rows start) (p.leg outside S out) ?_
  exact (closedHere.leg start T S out).mono (fun _ _ h => h)
    (fun _ _ _ h => ⟨Nat.le_trans (Nat.le_succ _) h.1,h.2⟩)

#print axioms Passage.first_hybrid
#print axioms Passage.hybrid_leg
end Smb.Bound.Sweep

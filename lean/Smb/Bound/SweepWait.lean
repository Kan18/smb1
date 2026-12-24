import Smb.Level.LegShift

/-!
# Start a leg after an arbitrary (possibly very long) menu delay

The witness in `Wait` is the actual arrival charge at which another
leg handed over. It may exceed the competing witness's arrival. The
exit carries the same offset and thus a meaningful local elapsed clock.
-/
namespace Smb.Bound.Sweep
open Smb.Plan Smb.Level

def Wait (floor : Nat) (A : Cls) : Cls :=
  fun k c => ∃ start, floor ≤ start ∧ Leg.Cls.later start A k c

theorem wait_leg {S : Spec} {T : Nat} {A E : Cls}
    (h : Leg S T A E) (floor : Nat) : Leg S (T+floor) (Wait floor A) (Wait floor E) := by
  rintro k c ⟨start,lo,z⟩
  have shifted := (h.shift start).deadline (T' := T+floor) (by omega)
  exact (shifted.mono (E' := Wait floor E) (A' := Leg.Cls.later start A)
    (fun _ _ e => e) (fun _ _ _ e => ⟨start,lo,e⟩)) k c z

theorem wait_from_zero {S : Spec} {T : Nat} {A : Plan.Core → Prop} {E : Cls}
    (h : Leg S T (fun k c => k = 0 ∧ A c) E) (floor : Nat) :
    Leg S (T+floor) (fun k c => floor ≤ k ∧ A c) (Wait floor E) :=
  (wait_leg h floor).mono
    (fun k _ z => ⟨k,z.1,Nat.le_refl _,Nat.sub_self k,z.2⟩) (fun _ _ _ e => e)

#print axioms wait_from_zero
end Smb.Bound.Sweep

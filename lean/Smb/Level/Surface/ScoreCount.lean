import Smb.Level.Surface.ScoreFrame
import Smb.Level.Surface.ScoreOwns
import Smb.Level.Surface.ScoreFire0
import Smb.Level.Surface.ScoreFire1
import Smb.Level.Surface.ScoreFire2
import Smb.Level.Surface.ScoreFire3
import Smb.Level.Surface.ScoreFire4
import Smb.Level.Surface.ScoreStill
import Smb.Level.Surface.ScoreHead
import Smb.Level.Surface.ScoreTails
import Smb.Level.Surface.LateLeg

/-!
# In how many frames points are added from the exit pipe on

`Count w r`: the points of the goombas in the slots 0 and 1 can still be added `w` times: three for a goomba on its feet, two for a flat one, one for a defeated one, and one for a number that has not come to `$2B`.
`Risen.count`: at the exit pipe `w` is 6. `Count.next`: a tick keeps it. `w` goes down by one for each slot whose time goes on from `$2B`, where the game adds the points (`paid`), and it may go up by one for each
slot whose flat goomba is on its feet behind the tick (`woken`).

Nothing is said of the sixth slot, whose number a power-up would set (`Surface/PrizeLate.lean`: there is none).
-/
namespace Smb.Level.Surface.Score
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {c c' : Plan.Core} {r r' : Ram} {w : Nat}

theorem checks : Checks where
  own0 q := ⟨_, _, own0, q.mem_all⟩
  own1 q o ho := let ⟨h, k⟩ := own1 o ho; ⟨h, _, k, q.mem_all⟩
  fire p hp := by
    simp only [hots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, fire_walk, by simp⟩
    · exact ⟨_, _, fire_flat, by simp⟩
    · exact ⟨_, _, fire_woke, by simp⟩
    · exact ⟨_, _, fire_stuck, by simp⟩
    · exact ⟨_, _, fire_none, by simp⟩
    · exact ⟨_, _, fire_none, by simp⟩
    · exact ⟨_, _, fire_none, by simp⟩
  still := stills
  six := sixes
  num := nums
  pass := passes
  head := head_ok
  tail := tails

/-! ## The level's number -/

/-- The two goombas behind the exit pipe. -/
def most : Nat := 6

/-! ## The count -/

def Count (w : Nat) (r : Ram) : Prop := ∃ w0 w1, w0 + w1 ≤ w ∧ Start w0 w1 r
/-- How many of the two slots had their points added between `r` and `r'`. -/
def paid (r r' : Ram) : Nat := rung (r (numT 0)).toNat (r' (numT 0)).toNat + rung (r (numT 1)).toNat (r' (numT 1)).toNat

/-- How many of the two slots had a flat goomba in front that is on its feet behind. -/
def wakes (k : Foe) (r r' : Ram) : Nat := if r k.state = 4 ∧ r' k.on = 1 ∧ r' k.kind = 6 ∧ r' k.state ∈ ([0, 1, 2, 3] : List UInt8) then 1 else 0
def woken (r r' : Ram) : Nat := wakes 0 r r' + wakes 1 r r'

theorem Count.mono {v : Nat} (h : Count w r) (e : w ≤ v) : Count v r := let ⟨a, b, s, k⟩ := h; ⟨a, b, by omega, k⟩

theorem lift_wakes {k : Foe} {q : Goon} (h : Has (q.cells k) r') : lift (r k.state).toNat q ≤ wakes k r r' := by
  unfold lift
  split
  · rename_i a
    obtain ⟨e, f⟩ := a
    have foot (h : Has (footC k [0, 1, 2, 3]) r') : r' k.on = 1 ∧ r' k.kind = 6 ∧ r' k.state ∈ ([0, 1, 2, 3] : List UInt8) :=
      ⟨by simpa [VS.mem] using h (k.on, .set [1]) (by simp [footC]), by simpa [VS.mem] using h (k.kind, .set [6]) (by simp [footC]),
        by simpa only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] using h (k.state, .set [0, 1, 2, 3]) (by simp [footC])⟩
    have F : r' k.on = 1 ∧ r' k.kind = 6 ∧ r' k.state ∈ ([0, 1, 2, 3] : List UInt8) := by
      cases q with
      | walk => exact foot h.left
      | woke => exact foot h.left
      | _ => cases f
    unfold wakes
    rw [ite_eq_left ⟨UInt8.toNat_inj.1 e, F⟩]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- **A tick.** -/
theorem Count.next {m : Nat} (h : Count w c.p.ram) (he : Entry late.Between c) (hst : Has stRoam c.p.ram) (t : Tick oneOne c m c') :
    ∃ v, v + paid c.p.ram c'.p.ram ≤ w + woken c.p.ram c'.p.ram ∧ Count v c'.p.ram := by
  obtain ⟨w0, w1, e, s⟩ := h
  obtain ⟨⟨q0, a0, b0⟩, ⟨q1, a1, b1⟩, o⟩ := score_frame checks he hst s m c' t
  have l0 := lift_wakes (r := c.p.ram) a0
  have l1 := lift_wakes (r := c.p.ram) a1
  exact ⟨_, by unfold PaidIn Paid at b0 b1; unfold paid woken; omega, _, _, Nat.le_refl _, ⟨q0, a0, Nat.le_refl _⟩, ⟨q1, a1, Nat.le_refl _⟩, o⟩

theorem _root_.Smb.Level.Surface.Walker.slot {n : Nat} {k : Foe} (h : Walker n r k) (z : r (numT k) = 0) : Slot k (Owes 3) r := by
  have ea : Has (early k) r := soon_iff.2 (by rw [z]; decide)
  have so : Has (some_ k) r := late_iff.2 (by rw [z]; decide)
  have b (q : Goon) (e : q.worth ≤ 3) : Owes 3 q (r (numT k)).toNat := by rw [z]; exact e
  cases h with
  | off h => exact ⟨.off, h.app so, b _ (by decide)⟩
  | flag h => exact ⟨.flag, h.app so, b _ (by decide)⟩
  | dead h => exact ⟨.dead, h.app ea, b _ (by decide)⟩
  | live h _ =>
    have st : (VS.set [0, 1, 2, 3, 4]).mem (r k.state) = true := h (k.state, _) (by simp [liveC])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at st
    have foot (l : List UInt8) (m : r k.state ∈ l) : Has (footC k l) r := fun d hd => by
      simp only [footC, paceC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h _ (by simp [liveC])
      · exact h _ (by simp [liveC])
      · simpa [VS.mem] using m
      · exact h _ (by simp [liveC])
    by_cases f : r k.state = 4
    · exact ⟨.flat, (foot [4] (by simp [f])).app ea, b _ (by decide)⟩
    · exact ⟨.walk, (foot [0, 1, 2, 3] (by rcases st with e | e | e | e | e <;> first | exact absurd e f | (rw [e]; decide))).app ea, b _ (by decide)⟩

theorem arrival_times : (numL.all fun a => (gAt Smb.Bound.Sweep.Rise.arrival.g a).sub (.set [0])) = true := by native_decide

/-- **At the exit pipe.** -/
theorem _root_.Smb.Level.Room.Risen.count (h : Risen c) : Count most c.p.ram := by
  have z (a : UInt16) (ha : a ∈ numL) : c.p.ram a = 0 := by simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 arrival_times a ha) (h.fits.glob a)
  obtain ⟨H, _⟩ := h.herd
  exact ⟨3, 3, Nat.le_refl _, H.zero.slot (z _ (by decide)), H.one.slot (z _ (by decide)), H.rest, H.six, fun k hk => z _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> decide)⟩

#print axioms Count.next
#print axioms Risen.count
end Smb.Level.Surface.Score

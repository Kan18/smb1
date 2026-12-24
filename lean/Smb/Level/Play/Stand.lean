import Smb.Level.Play.IdleTicks
import Smb.Level.Play.StandGrow
import Smb.Level.Play.StandFlower
import Smb.Level.Play.StandHurt
import Smb.Level.Play.StandSize

/-!
# An interrupted Mario is not moved

For any area that fits `clock`, any place and any size. `$0E` is his task, `$747` the count of the interruption, `$754` his size (1 is small), `$756` his state.

`Frozen r`: he grows (`$0E` = 9, `$747` at `$C6` or more), takes a flower (`$C`, `$C2` or more), or has just been hurt (`$A`, `$F1` or more). Below these counts the frame gives control back, or, from
`$A`, moves him. A frame from `Frozen` leaves (`Stood`):

* all the cells of `standing` as they are, whatever the enemies do: they cannot touch him;
* `$0E` as it is, and `$747` as it is (a paused frame) or less by 1;
* `$754` as it is, but in the two frames in which he changes size (`Sizing`: 9 with `$F9`, `$A` with `$F1`); there it may become 0 or 1.

Nothing is said of `$70B`, the flag of the change of size, which the drawing takes back when the picture is done.

`$714` and `$756` are in `standing`: `$756` is set before the interruption begins, and only his own routine writes `$714`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
namespace Idle

/-- Interrupted, and not moved in the next frame. -/
def Frozen (r : Ram) : Prop := (r 0x0E = 9 ∧ 0xC6 ≤ r 0x747) ∨ (r 0x0E = 0xC ∧ 0xC2 ≤ r 0x747) ∨ (r 0x0E = 0xA ∧ 0xF1 ≤ r 0x747)
/-- The next frame may change his size. -/
def Sizing (r : Ram) : Prop := (r 0x0E = 9 ∧ r 0x747 = 0xF9) ∨ (r 0x0E = 0xA ∧ r 0x747 = 0xF1)

/-- What a frame from `Frozen` leaves. -/
structure Stood (r r' : Ram) : Prop where
  cells : ∀ a ∈ standing, r' a = r a
  task : r' 0x0E = r 0x0E
  count : r' 0x747 = r 0x747 ∨ r' 0x747 = r 0x747 - 1
  size : ¬ Sizing r → r' 0x754 = r 0x754
  sized : r' 0x754 = r 0x754 ∨ r' 0x754 = 0 ∨ r' 0x754 = 1

/-- All that the game timer leaves alone here. -/
def stood : List UInt16 := 0x0E :: 0x747 :: 0x754 :: standing

theorem long_stood {m : Follow} : ∀ j ∈ longJs m, (∀ a b, j.1.eff a b → ∀ i ∈ stood, b i = a i) ∧ j.2 = m := by
  have out : ∀ i ∈ stood, (i < 0x800 ∧ i ≠ 0x787) ∧ inRanges (digitWrites 0xF7) i = false := by decide
  intro j hj
  simp only [longJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨fun a b e i _ => by rw [show b = a from e], rfl⟩
  · refine ⟨?_, rfl⟩
    rintro a b ⟨m, e, k⟩ i hi
    exact (k.same _ (out i hi).1.1 (out i hi).2).trans (e.2.2 _ (out i hi).1.1 (out i hi).1.2)
  · exact ⟨fun a b e i _ => by rw [show b = a from e], rfl⟩

/-- A paused frame changes nothing; any other counts `$747` down, and the rest of it is seen from `y`. -/
theorem stand_trail {m : Follow} {r r' : Ram} (t : Trail restC (effsOf (standJs m)) r r') :
    (∀ i ∈ stood, r' i = r i) ∨ ∃ y, (∀ i ∈ stood, i ≠ 0x747 → y i = r i) ∧ y 0x747 = r 0x747 - 1 ∧ Trail m (effsOf (longJs m)) y r' := by
  have rest {x y : Ram} (s : restC.Still x y) : ∀ i ∈ stood, y i = x i := fun i hi => s.1 i (by revert i; decide)
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl (rest t)
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s1, e, t⟩
  · exact .inl (rest (s.trans t))
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, e, t⟩
  · exact .inl (rest ((s.trans s1).trans t))
  have e : Tocked x y := e
  have z := rest ((s.trans s1).trans s2)
  have no9 : ∀ i ∈ stood, i ≠ 0x09 := by decide
  exact .inr ⟨y, fun i hi h7 => (e.2.2.2 i h7 (no9 i hi)).trans (z i hi), by rw [e.2.1, z 0x747 (by decide)], t⟩

theorem stood_of {r r' : Ram} (k : ∀ i ∈ stood, r' i = r i) : Stood r r' :=
  ⟨fun i hi => k i (by revert i; decide), k _ (by decide), .inl (k _ (by decide)), fun _ => k _ (by decide), .inl (k _ (by decide))⟩

private theorem in_stood : ∀ i ∈ standing, i ∈ stood ∧ i ≠ 0x747 := by decide

theorem still_stand {r r' : Ram} (t : Trail restC (effsOf (standJs standM)) r r') : Stood r r' := by
  rcases stand_trail t with k | ⟨y, k, k7, t⟩
  · exact stood_of k
  have mode : ∀ u v, standM.Still u v → (∀ i ∈ standM.held, u i = y i) → ∀ i ∈ standM.held, v i = y i := fun u v s q i hi => (s.1 i hi).trans (q i hi)
  have q := trail_all (fun u => ∀ i ∈ standM.held, u i = y i) long_stood mode mode (fun u v s q i hi => (s i hi).trans (q i hi)) t fun _ _ => rfl
  have e4 := (q 0x754 (by decide)).trans (k 0x754 (by decide) (by decide))
  exact ⟨fun i hi => (q i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))).trans (k i (in_stood i hi).1 (in_stood i hi).2),
    (q 0x0E (by decide)).trans (k 0x0E (by decide) (by decide)), .inr ((q 0x747 (by decide)).trans k7), fun _ => e4, .inl e4⟩

theorem size_stand {r r' : Ram} (z : Sizing r) (t : Trail restC (effsOf (standJs sizeM)) r r') : Stood r r' := by
  rcases stand_trail t with k | ⟨y, k, k7, t⟩
  · exact stood_of k
  have mode : ∀ u v, sizeM.Still u v → ((∀ i ∈ sizeM.held, u i = y i) ∧ (u 0x754 = y 0x754 ∨ u 0x754 = 0 ∨ u 0x754 = 1)) →
      (∀ i ∈ sizeM.held, v i = y i) ∧ (v 0x754 = y 0x754 ∨ v 0x754 = 0 ∨ v 0x754 = 1) :=
    fun u v s q => ⟨fun i hi => (s.1 i hi).trans (q.1 i hi), by
      rcases s.2 (0x754, .set [0, 1]) (List.mem_singleton.2 rfl) with k | k
      · have k : v 0x754 = u 0x754 := k
        rw [k]; exact q.2
      · exact .inr (by simpa [VS.mem] using k)⟩
  have q := trail_all (fun u => (∀ i ∈ sizeM.held, u i = y i) ∧ (u 0x754 = y 0x754 ∨ u 0x754 = 0 ∨ u 0x754 = 1)) long_stood mode mode
    (fun u v s q => ⟨fun i hi => (s i (by revert i; decide)).trans (q.1 i hi), by rw [s 0x754 (by decide)]; exact q.2⟩) t ⟨fun _ _ => rfl, .inl rfl⟩
  exact ⟨fun i hi => (q.1 i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))).trans (k i (in_stood i hi).1 (in_stood i hi).2),
    (q.1 0x0E (by decide)).trans (k 0x0E (by decide) (by decide)), .inr ((q.1 0x747 (by decide)).trans k7),
    fun n => absurd z n, by rw [← k 0x754 (by decide) (by decide)]; exact q.2⟩

theorem stand_free {m : Follow} : ∀ j ∈ standJs m, ∀ r, j.1.need r := fun j hj r => by
  simp only [standJs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl | rfl | rfl) | hj
  iterate 3 trivial
  exact time_free j (long_in j hj) r

private theorem grow_count : ∀ u : UInt8, 0xC6 ≤ u → u ≠ 0xF9 → (VS.set ((bytesFrom 0xC6 58).filter (· != 0xF9))).mem u = true := by
  have k : (allBytes.all fun u => !decide (0xC6 ≤ u) || u == 0xF9 || (VS.set ((bytesFrom 0xC6 58).filter (· != 0xF9))).mem u) = true := by native_decide
  intro u h n; simpa [h, n] using List.all_eq_true.1 k u (mem_allBytes u)
private theorem flower_count : ∀ u : UInt8, 0xC2 ≤ u → ¬ (0xC6 ≤ u ∧ u ≠ 0xF9) → (VS.set [0xC2, 0xC3, 0xC4, 0xC5, 0xF9]).mem u = true := by
  have k : (allBytes.all fun u => !decide (0xC2 ≤ u) || decide (0xC6 ≤ u ∧ u ≠ 0xF9) || (VS.set [0xC2, 0xC3, 0xC4, 0xC5, 0xF9]).mem u) = true := by native_decide
  intro u h n; have := List.all_eq_true.1 k u (mem_allBytes u); rw [decide_eq_true h, decide_eq_false n] at this; exact this
private theorem hurt_count : ∀ u : UInt8, 0xF1 ≤ u → u ≠ 0xF1 → (VS.set (bytesFrom 0xF2 14)).mem u = true := by
  have k : (allBytes.all fun u => !decide (0xF1 ≤ u) || u == 0xF1 || (VS.set (bytesFrom 0xF2 14)).mem u) = true := by native_decide
  intro u h n; simpa [h, n] using List.all_eq_true.1 k u (mem_allBytes u)

end Idle
open Idle

section
variable {A : Area} (hA : A.fitsClock = true) {c c' : Plan.Core} {n : Nat} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (tick : Tick oneOne c n c')
  (play : c'.p.ram 0x772 = 3)
include hA he t h0 tick play

/-- **An interrupted Mario is not moved.** -/
theorem Area.frozen (h100 : 100 ≤ count c.p.ram) (z : Frozen c.p.ram) : Stood c.p.ram c'.p.ram := by
  have fit {v w : VS} (e : v.mem (c.p.ram 0x0E) = true) (k : w.mem (c.p.ram 0x747) = true) : Play.Fit [(0x0E, v), early, (0x747, w), hundreds] c.p.ram :=
    .cons e (.cons (by simp [VS.mem, h0]) (.cons k (.cons (hundred t.digits h100) .nil)))
  rcases z with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩
  · by_cases k9 : c.p.ram 0x747 = 0xF9
    · exact size_stand (.inl ⟨e, k9⟩) (Area.idle_run hA he t tick play sizeS_start stand_size stand_free (fit (by simp [VS.mem, e]) (by simp [VS.mem, k9])))
    · exact still_stand (Area.idle_run hA he t tick play growS_start stand_grow stand_free (fit (by simp [VS.mem, e]) (grow_count _ k k9)))
  · by_cases k9 : 0xC6 ≤ c.p.ram 0x747 ∧ c.p.ram 0x747 ≠ 0xF9
    · exact still_stand (Area.idle_run hA he t tick play growS_start stand_grow stand_free (fit (by simp [VS.mem, e]) (grow_count _ k9.1 k9.2)))
    · exact still_stand (Area.idle_run hA he t tick play flowerS_start stand_flower stand_free (fit (by simp [VS.mem, e]) (flower_count _ k k9)))
  · by_cases k9 : c.p.ram 0x747 = 0xF1
    · exact size_stand (.inr ⟨e, k9⟩) (Area.idle_run hA he t tick play sizeS_start stand_size stand_free (fit (by simp [VS.mem, e]) (by simp [VS.mem, k9])))
    · exact still_stand (Area.idle_run hA he t tick play hurtS_start stand_hurt stand_free (fit (by simp [VS.mem, e]) (hurt_count _ k k9)))
end

#print axioms Area.frozen
end Smb.Level.Play

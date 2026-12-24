import Smb.Level.Surface.WideStrides
import Smb.Level.Surface.ApproachSane

/-!
# 1943 from what the frames by the pole do

`bound_1943_of_strides`: `bound_1943_of_legs` with small Mario's leg up to the grab put in. What is carried from the exit pipe to pixel 3155 may depend on the number of frames that were not
paused (`Counted Y`), as in `Unit.sane_way`. So the start of the leg knows `AtPole`: he is below pixel 3153, with the speed cells of an uninterrupted run or far behind.

What `bound_1943_of_strides` needs from elsewhere, by hypothesis:

* `A`: `CarriedOn X` for more than the enemies (`herd_kept`): what the frames by the pole and the legs behind it need, above all the map and the coins.
* `C`: `Counted Y` for his height and footing, `Soon.Fit` (its step is `Fit.next`), with `Airy` and `Inside`.
* `start`: `P 0` at pixel 3155. With `P k` = `Steer.Trail k` it is `Steer.Begins`, which `Soon.Fit.at_pole` gives from `Fit`, `AtPole` (known here), `Airy`, `Inside` and `$B5` = 1.
* `start`, `$B5` = 1: `Soon.grab_fit` does without it, `Steer.Begins` does not. Either it is carried in `Y`, or `P k` is a path that starts from `Fit`.
* `F`, a frame of the path: `Strides.tick` for `paused`, `goes`, `grabs` and `leaves`; `WideTurns.lean` says what `Steer.Turn` lacks for it.
* `F`, a frame of the path: the hypotheses `Steer.Elsewise` and `Steer.Boxes` of `Steer.turn_frame`, and `Steer.Able` in every frame.
* `F`, a frame that stops him: done in `WideHalts.lean` (`strides_of_ends`) for a Mario who is `Ranged`; that he is at most at pixel 3192.5 before each such frame has to be carried.
* `low`: from the grab at `$A2` or lower to `Onto 0`.
* `high`: from a grab above `$A2` to `Onto w` with the wait `w` for the flag, 8 or more.
* `D`: from `Onto w` to `Door` in `125 + w` frames, or a node of `Rest`.
* `W`: the leg of everyone else, `LateWide X`, which says of his place only `Hither` and nothing of his size; any grab is late enough (`wide_stretch_by` has the walk behind the grab; the frames up to the grab are open).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Level.Room (Sinking Risen)

variable {X G : Cls} {P Y : Nat → Cls} {T : Nat}

/-! ## The graph -/

/-- **Small Mario at pixel 3155, 231 frames that were not paused behind the exit pipe.** -/
def ShortAt (X : Cls) (Y : Nat → Cls) : Cls := fun q c => ShortWith X q c ∧ AtPole c ∧ Y 231 q c

/-- `to_short1'` with what is counted. -/
theorem to_short_at (A : CarriedOn X) (C : Counted Y) (hT : T ≤ 1910) : Leg oneOne T Risen1 fun q c => ShortAt X Y q c ∨ Rest X q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_counted (trail_counted.and (tidy_counted.and (A.carried.counted.and C))) (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) a (by omega) (by omega) (by omega)).mono
    (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨k, j, ⟨tr, ti, xq, y⟩, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Rest X q c :=
    ⟨.grown, k, h2, hn ▸ s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, xq, .inl ⟨by omega, by omega, by omega⟩, _, p.now⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    subst e
    exact .inl ⟨⟨⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩, s, xq⟩,
      ⟨tr.place e8, Stage.sane (ti e8 s) e8⟩, y⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr (sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega))
  · exact .inr (gr _ rfl s dn g)

/-- **From boot to pixel 3155**, or one of the other ways. -/
theorem small_way_at (A : CarriedOn X) (C : Counted Y) (hT : T ≤ 1910) : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => ShortAt X Y q c ∨ Rest X q c :=
  Unit.onward (Unit.onward (Unit.onward (Unit.onward to_pipe1' to_room1') (to_side1' hT)) to_risen1') (to_short_at A C hT)

/-- **`bound_1943_of_legs` for a leg `L` that starts from any class `B` that small Mario's way leads to.** -/
theorem bound_1943_of_way {B : Cls} (A : CarriedOn X) (way : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c) fun q c => B q c ∨ Rest X q c)
    (L : Leg oneOne 1910 B (Rest X)) (W : Leg oneOne 1910 (LateWide X) (Rest X)) : Plan.CpuCleanBound 1943 := by
  let N : Option Unit.Spot → Cls := fun i => i.elim (fun q c => q = 0 ∧ Boot.Start c) (wides X)
  have some {q : Nat} {c : Plan.Core} (h : Rest X q c) : ∃ j, N j q c := h.elim fun i h => ⟨.some i, h⟩
  refine (bound_oneOne 1943).1 (bound_of_graph oneOne 1910 N (fun c h => ⟨.none, rfl, h⟩) fun i => ?_)
  have go {i : Unit.Spot} (h : Leg oneOne 1910 (wides X i) (Rest X)) : Leg oneOne 1910 (N (.some i)) fun q c => ∃ j, N j q c := h.mono (fun _ _ h => h) fun _ _ _ h => some h
  match i with
  | .none => exact (way.comp L).mono (fun _ _ h => h) fun _ _ _ h => some h
  | .some .hurt => exact go (hurt_spot Pipe.blank_checks Pipe.cap_checks walk_checks near_checks)
  | .some .page => exact go (page_spot Pipe.blank_checks Pipe.cap_checks walk_checks near_checks)
  | .some .page5 => exact go (page5_spot walk_checks near_checks)
  | .some .half => exact go (half_spot walk_checks near_checks)
  | .some .dead => exact go dead_spot
  | .some .over => exact go over_spot
  | .some .last => exact go (last_spot (Nat.le_refl _))
  | .some .grown => exact go (grown_spot A (Nat.le_refl _))
  | .some .sink => exact go sink_spot
  | .some .room => exact go (room_spot (Nat.le_refl _))
  | .some .fallout => exact go fallout_spot
  | .some .side => exact go side_spot
  | .some .risen => exact go (risen_spot A (Nat.le_refl _))
  | .some .late => exact go W

/-! ## Small Mario's leg -/

/-- **`short_stretch_by` from any class `B` that says `Short1`.** -/
theorem stretch_from {B : Cls} {Onto : Nat → Cls} (short : ∀ {q c}, B q c → Short1 q c)
    (G : ∀ N E M, Leg oneOne 1910 (fun q c => B q c ∧ Tied N E M q c.p.ram) fun q c => (∃ w, Onto w q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c)
    (D : ∀ w N E k, Leg oneOne 1910 (fun q c => Onto w q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + w) E q c.p.ram ∨ Rest X q c) : Leg oneOne 1910 B (Rest X) := by
  let Held (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ ∃ w, Onto w q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1606 ≤ n + count c.p.ram + w
  refine Leg.comp (B := Held) ?_ ?_
  · intro q₀ c₀ b
    have s := short b
    obtain ⟨n, n1, n2, n3, n4⟩ := s.2.2.2.2.2.2.2.2.1
    refine ((G n (q₀ - n) (left c₀.p.ram + n)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨s.1, b, n, Nat.le_refl _, by omega, n3, Nat.le_refl _⟩
    rintro ⟨w, o, m, m1, m2, m3, m4⟩
    exact ⟨lo, w, o, m, by omega, m3, by omega⟩
  · refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ door_sharp
    rintro q₀ c₀ ⟨lo, w, o, n, n1, n2, n3⟩
    refine ((D w n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
    rintro ⟨d, k, m, m1, m2, m3⟩
    exact ⟨lo, d, m, m2, m3, by omega⟩

/-- **1943 from the frames by the pole.** `X` is carried from the exit pipe on through anything, `Y` by the count of small Mario's frames up to pixel 3155, `P` by the count from there to the grab;
`G` is known behind the grab, beside `X`, and `Onto w` says that it is `125 + w` frames from there to `Door`. -/
theorem bound_1943_of_strides {Onto : Nat → Cls} (A : CarriedOn X) (C : Counted Y) (F : Strides X P G) (start : ∀ {q c}, ShortAt X Y q c → P 0 q c)
    (low : ∀ {q c}, Clings q c → X q c → G q c → 0xA2 ≤ c.p.ram 0xCE → Onto 0 q c)
    (high : ∀ {q c}, Clings q c → X q c → G q c → c.p.ram 0xCE < 0xA2 → ∃ w, 8 ≤ w ∧ Onto w q c)
    (D : ∀ w N E k, Leg oneOne 1910 (fun q c => Onto w q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + w) E q c.p.ram ∨ Rest X q c)
    (W : Leg oneOne 1910 (LateWide X) (Rest X)) : Smb.Plan.CpuCleanBound 1943 :=
  bound_1943_of_way A (small_way_at A C (Nat.le_refl _))
    (stretch_from (fun h => h.1.1) (grab_leg_with (Z := fun q c => AtPole c ∧ Y 231 q c) A F (fun s z => start ⟨s, z⟩) low high) D) W

#print axioms to_short_at
#print axioms bound_1943_of_strides
end Smb.Level.Surface.Wide

import Smb.Level.Surface.StandWake

/-!
# His height and speed at the enemies

`Strides.post_airy` and `Strides.sky_airy`: `Strides.post` and `Strides.sky` (RoverStep.lean), and he is `Aloft` at the enemies if he is in normal control there. There `HowR.goes` gives `Rove` only if he
is `Airy`, and behind an injury `Falling.sound_frame` says nothing.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play Smb.Routine
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Falling (Collided Downed Lower Airy Aloft)

variable {r s q : Ram} {c : Plan.Core} {n : Nat}

/-- **The collision, wherever he is, keeps `Aloft`.** -/
theorem aloft_collided (h : Aloft q) (live : q 0x716 = 0) (engine : q 0x0E = 8) (spring : q 0x70E = 0) : Aloft (collided q) := by
  have en : bgcEnter q = true := by unfold bgcEnter; rw [live, engine]; decide
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre q i = q i := bgcPre_other q h1 h2
  have ks : ∀ i ∈ ([0x416, 0x709, 0x70A] : List UInt16), collided q i = q i := fun i hi =>
    collided_keep q (by revert i; decide) (by revert i; decide) (by revert i; decide)
  have st : bgcPre q 0x1D = 1 ∨ bgcPre q 0x1D = 2 := by
    have : bgcPre q 0x1D = (bif q 0x704 != 0 then 1 else bif q 0x1D == 0 || q 0x1D == 3 then 2 else q 0x1D) := by unfold bgcPre; rw [en]; rfl
    rw [this]
    cases q 0x704 != 0
    · rcases h.state with e | e | e <;> rw [e] <;> decide
    · exact .inl rfl
  have keep (c1 : collided q 0x1D = bgcPre q 0x1D) (c2 : collided q 0x9F = q 0x9F) (c3 : collided q 0x433 = q 0x433) (c4 : collided q 0xCE = q 0xCE) : Aloft (collided q) := by
    refine ⟨h.toAiry.keeps (fun i hi => ?_) (.inr ?_), .inr (by rw [c1]; exact st)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c4
      · exact ks _ (by simp)
      · exact c2
      · exact c3
      · exact ks _ (by simp)
      · exact ks _ (by simp)
    · rw [c1]; rcases st with e | e <;> rw [e] <;> decide
  rcases collided_form q with ⟨_, e⟩ | e
  · exact keep (e _ (by decide)) ((e _ (by decide)).trans (o (by decide) (by decide))) ((e _ (by decide)).trans (o (by decide) (by decide)))
      ((e _ (by decide)).trans (o (by decide) (by decide)))
  · obtain ⟨c1, c2, c3⟩ := foot_cells (bgcPre q) (bgcY (bgcPre q)) ((o (by decide) (by decide)).trans spring)
    have c4 := foot_CE (bgcPre q) (bgcY (bgcPre q))
    replace c1 := (e _ (by decide)).trans c1
    replace c2 := (e _ (by decide)).trans c2
    replace c3 := (e _ (by decide)).trans c3
    replace c4 := (e _ (by decide)).trans c4
    rw [o (i := 0xCE) (by decide) (by decide)] at c4
    rw [o (i := 0x433) (by decide) (by decide)] at c3
    generalize lands cart (bgcPre q) (bgcY (bgcPre q)) = L at c1 c2 c3 c4
    cases L
    · rw [Bool.cond_false] at c1 c2 c3 c4
      rcases head_cases (bgcPre q) (bgcY (bgcPre q)) with k | ⟨up, k⟩
      · exact keep c1 (c2.trans (k.trans (o (by decide) (by decide)))) c3 c4
      · rw [o (i := 0x9F) (by decide) (by decide)] at up
        -- `Airy.hits` with `$1D` as it was, and then `$1D`
        let u : Ram := fun i => if i = 0x1D then q 0x1D else collided q i
        have hu : Airy u := by
          refine h.toAiry.hits up (.inl (c2.trans k)) fun i hi => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact c4
          · exact ks _ (by simp)
          · exact c3
          · exact ks _ (by simp)
          · exact ks _ (by simp)
          · rfl
        refine ⟨hu.keeps (fun i hi => ?_) (.inr ?_), .inr (by rw [c1]; exact st)⟩
        · have : i ≠ 0x1D := by revert i; decide
          show _ = if i = 0x1D then _ else _
          rw [ite_eq_right this]
        · rw [c1]; rcases st with e | e <;> rw [e] <;> decide
    · rw [Bool.cond_true] at c1 c2 c3 c4
      exact ⟨h.toAiry.lands c4 c2 c3 ks, .inl c1⟩

/-- **Behind his movement.** -/
theorem Strides.aloft (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) : Aloft c.p.ram := by
  have h := x.steered.same
  exact ⟨(f.air h).went (by rw [h _ (by decide)]; exact f.state) (h.dry (mem_dry m).1) (by rw [h _ (by decide), r8]; decide) x.moved.agree, x.falls.state⟩

/-- **Short of the pole.** -/
theorem _root_.Smb.Level.Surface.Falling.Collided.aloft {q e : Ram} (C : Collided q e) (h : Aloft q) (q8 : q 0x0E = 8) (e8 : e 0x0E = 8) : Aloft e := by
  rcases C.riding (r0 := q) ⟨h, .inl q8, fun _ _ => rfl⟩ with ⟨R, _⟩ | E
  · exact R.aloft
  · unfold Falling.Elsewhere at E; rw [e8] at E; exact absurd E (by decide)

/-! ## At the pole's columns, and above the screen -/

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

/-- `Strides.post`. -/
theorem Strides.post_airy (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (V : Rove r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (p : AtPost c.p.ram) : Thru late.spec [] c fun d => AtR n r d ∧ (d.p.ram 0x0E = 8 → Aloft d.p.ram) := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _, n4⟩ => ?_
  have core : AtR n r c4 := by
    refine ⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1.1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => ?_,
      n4.trans ((hm _ (by decide) (by decide)).trans x.turn), ?_⟩
    · have k := foe_kept i hi
      rw [a4 i (all_cell (foe_cell k)), hm i (foe_out i k).1 (foe_out i k).2, x.held i hi]
    have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
    have through (i : UInt16) (hi : i ∈ all) (o : i < 0x800 ∧ inRanges hitRanges i = false) : c4.p.ram i = c.p.ram i := (a4 i hi).trans (hm i o.1 o.2)
    cases hit with
    | free off cc =>
      have al : Alike (collided c.p.ram) c4.p.ram :=
        ⟨(kc _ (by decide)).trans (cc _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (cc i (mcell_out (path_mcell i hi)))⟩
      have pu : Pushes c.p.ram c4.p.ram := (hit_place si so).same al.2
      have b1 := hit_by1 si so
      have e8 : c4.p.ram 0x0E = 8 := by
        rw [kc _ (by decide), cc _ (by decide)]
        exact (collided_other c.p.ram (by decide) (by decide) (by decide)).trans si.engine
      have L := hit_lower si so
      have low : Lower c.p.ram c4.p.ram := ⟨al.1.trans L.1, (al.2 _ (by decide)).trans L.2.1, by rw [al.2 0xCE (by decide)]; exact L.2.2⟩
      have page : c4.p.ram 0xB5 = c.p.ram 0xB5 := low.1
      have R : Soon.Run s c.p.ram c4.p.ram := {
        sink := f.sink m r8 h x.moved, moves := f.moves m r8 h, air := f.air h, live := si.live, engine := si.engine, spring := si.spring, dry := si.dry
        floor := Soon.Site.under si, tall := fun i hi => al.2 i (by revert i; decide), page := page, calm := fun i hi => al.2 i (by revert i; decide) }
      have ground : (c4.p.ram 0xB5 = 1 → Grounded c4.p.ram) ∧ c4.p.ram 0xB5 ≤ 1 := ⟨R.grounded (f.ground h), by rw [page, p.2]; decide⟩
      refine x.goes f m w lo hi e8 (fun air => x.rove f m r8 V low (fun _ _ up => R.rises up) ground pu ?_ (fun i hi => ?_) fun sn _ _ => x.stay f m r8 V p al low air sn) pu
        (fun i hi => ?_) (fun k hk g => ?_) (fun i hi => ?_) ?_
      · rw [al.2 0x57 (by decide)]; exact hit_speed si so
      · exact (al.2 i (by revert i; decide)).trans (collided_other c.p.ram (by revert i; decide) (by revert i; decide) (by revert i; decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact through _ (all_cell (by decide)) (by decide)
        · exact through _ (all_cell (by decide)) (by decide)
        · exact through _ (all_tick (by decide)) (by decide)
      · refine Falling.Untouched.downed hk (fun i hi => ?_) g
        have o := foe_kept i (two_kept i hi)
        exact through i (all_cell (foe_cell o)) (foe_out i o)
      · exact through i (all_cell (by revert i; decide)) (by revert i; decide)
      · unfold By1 Push.px at b1 ⊢
        rw [al.2 0x400 (by decide), al.2 0x6D (by decide), al.2 0x86 (by decide)]; exact b1
    | pole on held =>
      obtain ⟨u, v, eu, ev, k⟩ := held
      exact .grabs (by rw [kc _ (by decide), ← ev]; exact k.routine) (by rw [kc _ (by decide), ← ev, k.height, eu]; exact x.hold f m r8 V p on)
  refine ⟨core, fun e8 => ?_⟩
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  cases hit with
  | free off cc =>
    have al : Alike (collided c.p.ram) c4.p.ram :=
      ⟨(kc _ (by decide)).trans (cc _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (cc i (mcell_out (path_mcell i hi)))⟩
    exact al.aloft (aloft_collided (x.aloft f m r8) si.live si.engine si.spring)
  | pole on held =>
    obtain ⟨u, v, eu, ev, k⟩ := held
    have e4 : c4.p.ram 0x0E = 4 := by rw [kc _ (by decide), ← ev]; exact k.routine
    rw [e4] at e8; exact absurd e8 (by decide)

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ five ++
    [0x57, 0x0E, 0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400, 0x09, 0x70B, 0x747, 0x791]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- `Strides.sky`. -/
theorem Strides.sky_airy (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (z : c.p.ram 0xB5 = 0) : Thru late.spec V c fun d => AtR n r d ∧ (d.p.ram 0x0E = 8 → Aloft d.p.ram) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', s1⟩ => ?_
  have e := clear_of s' sky_out
  have eB : d.p.ram 0xB5 = c.p.ram 0xB5 := e _ (by simp)
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have pu : Pushes c.p.ram d.p.ram := .inl (by unfold placeR; rw [e 0x6D (by simp), e 0x86 (by simp), e 0x400 (by simp)]; exact Int.le_refl _)
  have no {P : Prop} (one : d.p.ram 0xB5 = 1) : P := by rw [eB, z] at one; exact absurd one (by decide)
  have low : Lower c.p.ram d.p.ram := ⟨eB, e _ (by simp), by rw [e 0xCE (by simp)]; exact UInt8.le_refl _⟩
  refine ⟨?_, fun _ => (x.aloft f m r8).kept (fun i hi => e i (by
    simp only [Falling.vert, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) s1⟩
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    (e _ (by simp)).trans x.turn, x.goes f m w lo hi ((e _ (by simp)).trans x.eight.1) (fun _ => x.rove f m r8 v low (fun one => by rw [z] at one; exact absurd one (by decide))
      ⟨fun one => no one, by rw [eB, z]; decide⟩ pu (.inl (e _ (by simp))) (fun a ha => e a (by simp [ha])) fun _ one => no one) pu (fun a ha => e a ?_) (fun k hk g => ?_)
      (fun a ha => e a (by simp [ha])) b1⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hy))))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp
  · exact Falling.Untouched.downed hk (fun a ha => e a (by simp [two_kept a ha])) g

#print axioms Strides.post_airy
#print axioms Strides.sky_airy
end Smb.Level.Surface.Steer

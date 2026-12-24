import Smb.Level.Surface.PerchEnds
import Smb.Level.Surface.FreshTick

/-!
# A hurt Mario who has not jumped: `Drifting` over the frames in which his routine runs

`Rolled.drifts`: such a frame keeps `Fresh r → Drifting n r`, left of pixel 3132, with `Short` for the place.

* A frame that moves him (`Drifting.moves`): his arc goes on, or he bumps into something, and goes on as `kick`.
* A frame in which his size changes (`Drifting.sizes`): his height and speed stand still. If a wall or the screen's edge takes him to the right he is not above the last stair, and goes on as `ledge`, `shoved` or `stomp`.

Nothing is asked of bricks (`Unbroken`): who bumps his head here is too late at the pole.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Perched (Lets touch_bends)

variable {n : Nat} {r q e : Ram}

/-! ## The numbers of 1-1 -/

/-- Pixel 2870. -/
local notation "hills" => 734720
/-- Pixel 3041: he can stand on the stairs left of it. -/
local notation "past" => 778496

/-- **What the collision does to him**: nothing, or he does not rise faster than from a brick, and if he is over the stairs he is not above the last one. -/
theorem lets_two (L : Lets q e) (page : q 0xB5 ≤ 1) (hi : placeR q < 802816) :
    (drop e = drop q ∧ fast e = fast q) ∨ (-512 ≤ fast e ∧ (733952 ≤ placeR q → 0x3000 ≤ drop e)) := by
  have same (k : ∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), e i = q i) : drop e = drop q ∧ fast e = fast q :=
    ⟨drop_same fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact L.touch.kept _ (by decide)
      · exact k _ (by decide)
      · exact L.touch.kept _ (by decide), fast_same (k _ (by decide)) (k _ (by decide))⟩
  have B := touch_bends L.touch
  have low (one : q 0xB5 = 1) (h : ¬ (∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), e i = q i)) (far : 733952 ≤ placeR q) : 0x3000 ≤ drop e :=
    (bends_height B one).2.1 (UInt8.not_lt.1 fun k => h (L.skip (.inr ⟨one, hi, .inl ⟨k, far⟩⟩)).2)
  by_cases h : ∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), e i = q i
  · exact .inl (same h)
  have one : q 0xB5 = 1 := (Steer.byte_two page).resolve_left fun z => h (L.skip (.inl z)).2
  rcases B.how with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
  · refine absurd (fun i hi => ?_) h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · have w := fast_up (q := e) h2 (by decide)
    rw [show (0xFE : UInt8).toNat = 254 from rfl] at w
    exact .inr ⟨by omega, low one h⟩

/-- **From here on**, over the stairs and not above the last one, in the air. -/
theorem Drifts.anew (t : 0x3000 ≤ drop e) (quick : fast e < -720 → ∃ m, Above Origin.stomp.start m e) (pg : fast e < 0 → 0x28 ≤ (e 0x709).toNat) (pd : e 0x70A = 0x28)
    (p : placeR e < past) (late : placeR e < 721792 + 128 * (n : Int)) : Drifts n e := by
  have d : (0x28 : Int) ≤ (e 0x70A).toNat := by rw [pd]; decide
  by_cases u : 0 ≤ fast e
  · exact Drifts.ledge t u pd (by omega)
  by_cases v : fast e < -720
  · obtain ⟨m, h⟩ := quick v
    exact ⟨.stomp, m, h, by simp only [Origin.reach]; omega⟩
  · exact ⟨.shoved, 0, ⟨t, by show (-720 : Int) ≤ _; omega, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, d⟩, by simp only [Origin.reach]; omega⟩

theorem Origin.reach_up {m : Nat} (k : Origin) : k.reach n m ≤ k.reach (n + 1) m := by cases k <;> simp only [Origin.reach] <;> omega

/-- **A frame that moves him.** -/
theorem Drifting.moves (D : Drifting n r) (R : Rise r q) (L : Lets q e) (K : High e) (A : Arc (n + 1) e) (F : Steer.Fresh e) (page : q 0xB5 ≤ 1) (hq : placeR q < 802816)
    (near : placeR e ≤ placeR q + 256) (hp : placeR e ≤ placeR r + 640 ∨ placeR e < 256 * (placeR r / 256 + 3)) (p : placeR e < past) (late : placeR e < 723712 + 128 * ((n : Int) + 1)) :
    Drifting (n + 1) e := by
  have qd : q 0x70A = 0x28 := (L.touch.kept _ (by decide)).symm.trans F.1
  obtain ⟨pg, pd⟩ := fresh_pull F K
  obtain ⟨qs, qk⟩ := D.speeds R qd
  have two := lets_two L page hq
  refine ⟨by rcases two with k | k <;> omega, fun k => ?_, fun far => ?_⟩
  · obtain ⟨t, w⟩ := two.resolve_right fun x => by omega
    obtain ⟨m, h⟩ := qk (by omega)
    exact ⟨m, above_same rfl rfl h t w pg pd⟩
  by_cases z : e 0x1D = 0
  · exact .inl ⟨z, .inl ⟨p, ((A.rest far).1 z).1⟩⟩
  refine .inr ⟨z, ?_⟩
  by_cases far0 : hills ≤ placeR r
  rotate_left
  · exact Drifts.any K (by rcases two with k | k <;> omega) pg pd (by omega)
  rcases two with ⟨t, w⟩ | ⟨w, t⟩
  · rcases D.arcing R qd far0 hp with ⟨k, m, h, l⟩ | ⟨h, h0⟩
    · exact ⟨k, m, above_same (by cases k <;> rfl) (by cases k <;> rfl) h t w pg pd, l⟩
    · exact Drifts.ledge (by omega) (by omega) F.1 (by omega)
  · have t := t (by omega)
    by_cases u : 0 ≤ fast e
    · exact Drifts.ledge t u F.1 (by omega)
    · exact ⟨.kick, 0, ⟨t, w, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩, by simp only [Origin.reach]; omega⟩

/-- **A frame in which his size changes.** `up`: what takes him to the right does so only below the last stair's top. -/
theorem Drifting.sizes (D : Drifting n r) (t0 : drop q = drop r) (w0 : fast q = fast r) (s0 : q 0x1D = r 0x1D) (row : r 0x1D = 0 → fast r = 0) (L : Lets q e) (K : High e) (A : Arc (n + 1) e) (F : Steer.Fresh e)
    (page : q 0xB5 ≤ 1) (hq : placeR q < 802816) (near : placeR e ≤ placeR q + 256) (up : placeR r < placeR e → 735360 ≤ placeR e → 0x3000 ≤ drop e) (p : placeR e < past)
    (late : placeR e < 721792 + 128 * ((n : Int) + 1)) : Drifting (n + 1) e := by
  obtain ⟨pg, pd⟩ := fresh_pull F K
  have two := lets_two L page hq
  have slow := D.slow
  have quick : fast e < -720 → ∃ m, Above Origin.stomp.start m e := fun k => by
    obtain ⟨t, w⟩ := two.resolve_right fun x => by omega
    obtain ⟨m, h⟩ := D.quick (by omega)
    exact ⟨m, above_same rfl rfl h (t.trans t0) (w.trans w0) pg pd⟩
  have slow' : -1024 ≤ fast e := by rcases two with k | k <;> omega
  refine ⟨slow', quick, fun far => ?_⟩
  by_cases z : e 0x1D = 0
  · exact .inl ⟨z, .inl ⟨p, ((A.rest far).1 z).1⟩⟩
  refine .inr ⟨z, ?_⟩
  have low (t : 0x3000 ≤ drop e) : Drifts (n + 1) e := Drifts.anew t quick pg F.1 p (by push_cast; omega)
  by_cases early : placeR e < 735360
  · exact Drifts.any K (by omega) pg pd (by omega)
  by_cases go : placeR r < placeR e
  · exact low (up go (by omega))
  clear early
  have back : placeR e ≤ placeR r := Int.not_lt.1 go
  have far0 : hills ≤ placeR r := Int.le_trans far back
  rcases two with ⟨t, w⟩ | ⟨_, t⟩
  · rcases D.rest far0 with ⟨a, b⟩ | ⟨_, k, m, h, l⟩
    · have b : 0x3000 ≤ drop r := b.elim (·.2) fun b => Int.le_trans (by decide) b
      exact low (by rw [t, t0]; exact b)
    · exact ⟨k, m, above_same (by cases k <;> rfl) (by cases k <;> rfl) h (t.trans t0) (w.trans w0) pg pd, Int.lt_of_le_of_lt back (Int.lt_of_lt_of_le l k.reach_up)⟩
  · exact low (t (by omega))

end Smb.Level.Surface.Arcs

namespace Smb.Level.Surface.Perched
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Steer Smb.Level.Surface.Arcs

variable {K K' n w : Nat} {r r' q e : Ram}

/-- **`Drifting` over a frame that moves him**, as `Poise.moves`. -/
theorem Poise.drift_moves (P : Poise K n r) (Q : Poise K' (n + 1) e) (D : Steer.Fresh r → Drifting n r) (F : Steer.Fresh e) (e8 : r 0x0E = 8) (z : r 0x70B = 0) (st : Play.Stepped r q) (L : Lets q e)
    (lo : 1024 ≤ placeR q) (hi : placeR q < 802816) (gain : placeR e ≤ placeR r + 640 ∨ Rimmed r e) (p : placeR e < 778496) (late : placeR e < 723712 + 128 * ((n : Int) + 1)) : Drifting (n + 1) e := by
  have R := P.rises e8 z st
  have qA : q 0x70A = 0x28 := (L.touch.kept _ (by decide)).symm.trans F.1
  have g0 : r 0x70A = 0x28 := by
    cases R with
    | stand _ _ _ d => exact d.symm.trans qA
    | jump _ d _ => rw [qA] at d; exact absurd d (by decide)
    | fly _ f => exact f.d.symm.trans qA
  have page : q 0xB5 ≤ 1 := by rw [← L.touch.kept 0xB5 (by decide)]; exact Q.perch.page
  exact (D (P.fresh g0)).moves R L Q.arc.high Q.arc F page hi (L.aside.near (by omega) (by omega)).2.most (rim_slide gain) p late

/-- **`Drifting` over a frame that does not**, as `Poise.sizes`. -/
theorem Poise.drift_sizes (P : Poise K n r) (Q : Poise K' (n + 1) e) (D : Steer.Fresh r → Drifting n r) (F : Steer.Fresh e) (st : Play.Sizing r q) (L : Lets q e) (lo : 1024 ≤ placeR q) (hi : placeR q < 777472)
    (on : placeR q ≤ placeR r ∨ placeR q ≤ placeR r + 256 ∧ (734720 ≤ placeR r → 0x3000 ≤ drop r)) (p : placeR e < 778496) (late : placeR e < 721792 + 128 * ((n : Int) + 1)) : Drifting (n + 1) e := by
  have ag := st.agree P.aloft.state
  have S : Sizes r q := .of st.dry P.aloft.state fun i hi => ag i (by revert i; decide)
  have most := (L.aside.near (by omega) (by omega)).2.most
  have page : q 0xB5 ≤ 1 := by rw [← L.touch.kept 0xB5 (by decide)]; exact Q.perch.page
  have qA : q 0x70A = 0x28 := (L.touch.kept _ (by decide)).symm.trans F.1
  have still : q 0x1D = r 0x1D ∧ airOf q = airOf r := by
    rcases S.how with ⟨s, a, _⟩ | ⟨_, _, a, _⟩
    · exact ⟨s, a⟩
    · have k := FrontOf.leap_pull (airOf r).p (r 0x700)
      rw [← a] at k
      exact absurd (show (airOf q).d = 0x28 from qA) ((by decide : ∀ p ∈ FrontOf.pulls, p.2 ≠ 0x28) _ k)
  obtain ⟨s, a⟩ := still
  have g0 : r 0x70A = 0x28 := (congrArg AirS.d a : q 0x70A = r 0x70A).symm.trans qA
  have pC : cat (q 0xCE) (q 0x416) = cat (r 0xCE) (r 0x416) := congrArg AirS.p a
  have t0 : drop q = drop r := drop_same fun i hi => by
    have c : q 0xCE = r 0xCE ∧ q 0x416 = r 0x416 := by
      unfold cat at pC; generalize q 0xCE = a at *; generalize q 0x416 = b at *; generalize r 0xCE = c at *; generalize r 0x416 = d at *; constructor <;> bv_decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact S.page
    · exact c.1
    · exact c.2
  have w0 : Arcs.fast q = Arcs.fast r := by
    have w : cat (q 0x9F) (q 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w a
    unfold Arcs.fast; rw [w]
  have row (z : r 0x1D = 0) : Arcs.fast r = 0 := by
    have w : cat (r 0x9F) (r 0x433) = 0 := (P.aloft.row z).2
    unfold Arcs.fast; rw [w]; rfl
  refine (D (P.fresh g0)).sizes t0 w0 s row L Q.arc.high Q.arc F page (by omega) most (fun go ft => ?_) p late
  rcases lets_two L page (by omega) with ⟨t, _⟩ | ⟨_, t⟩
  rotate_left
  · exact t (by omega)
  by_cases st : placeR e = placeR q
  · obtain ⟨_, k⟩ := on.resolve_left fun k => by omega
    rw [t, t0]; exact k (by omega)
  · have one : q 0xB5 = 1 := (byte_two page).resolve_left fun z => st (L.stay (.inl z))
    have c : 0x30 ≤ q 0xCE := UInt8.not_lt.1 fun k => st (L.stay (.inr ⟨one, ⟨by omega, .inl ⟨k, by omega⟩⟩, k⟩))
    exact (bends_height (touch_bends L.touch) one).2.1 c

/-! ## The frame -/

open Smb.Level.Play.Shrink (Front Paused still)
open Smb.Level.Play.Ache (Runs Left)

/-- **A frame in which his routine runs keeps `Drifting`.** `Q`, `S`, `T`: his heights and his place behind it. -/
theorem Rolled.drifts (R : Rolled r r') (eA : r' 0x0E = 0xA) (zA : r 0x0E = 0xA) (hw : w ≤ 65000) (W : Wide.Whole w r) (P : Poise K n r) (Q : Poise K' (n + 1) r') (E : Edged r) (hl : Hills r)
    (lo : 2048 ≤ placeR r) (p0 : placeR r < 777216) (p1 : placeR r' < 777216) (S : Short (n + 1) r') (T : Tight n r r') (c : 202 ≤ (r 0x747).toNat ∧ (r 0x747).toNat ≤ 240) (c' : 201 ≤ (r' 0x747).toNat)
    (D : Steer.Fresh r → Drifting n r) (F : Steer.Fresh r') : Drifting (n + 1) r' := by
  have G := fun z => R.gain eA z hw W lo
  cases R with
  | paused same =>
    have k (i : UInt16) (hi : i ∈ poiseL) : r' i = r i := same i ((by decide : ∀ i ∈ poiseL, i ∈ Shrink.idleM.held) i hi)
    exact ((D (P.fresh ((k _ (by decide)).symm.trans F.1))).same fun i hi => k i (by revert i; decide)).wait
  | runs p d s f m sd map left reads =>
    have pr (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) : p i = r i := f.same i hi a b
    have pp (i : UInt16) (hi : i ∈ poiseL) : p i = r i := pr i ((by decide : ∀ i ∈ poiseL, i ∈ still) i hi) ((by decide : ∀ i ∈ poiseL, i ≠ 0x747) i hi) ((by decide : ∀ i ∈ poiseL, i ≠ 0x09) i hi)
    obtain ⟨g, _, _, _, e, e'⟩ := front_wide hw W f
    obtain ⟨p1', p2⟩ := runs_place hw W f m
    have near := runs_near hw W f m
    have ps := same_place sd
    have hs : HillsBy 19712 s := HillsBy.moved hl (fun a ha => map a ((by native_decide : ∀ a ∈ hillCells, a ∈ Play.Mapped.blocks) a ha)) (by rw [ps]; exact p2) (by rw [ps]; exact near)
    have px : Push.px p = Push.px r := Rolled.gain.front_px f
    have ap := edge_place r'
    have hT := (r' 0x747).toNat_lt
    rcases m with ⟨z, m⟩ | m
    · have ne : p 0x0E ≠ 0x0B ∧ p 0x0E ≠ 7 := by rw [pr _ (by decide) (by decide) (by decide), zA]; decide
      have St : Play.Steer p := ⟨z, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩
      have L : Lets (freed d) r' := lets_of left reads eA (fun i hi n => (freed_same d n).trans (sd i hi).symm) fun _ => hs
      have fd : placeR (freed d) = placeR d := by unfold placeR; rw [freed_same d (by decide), freed_same d (by decide), freed_same d (by decide)]
      obtain ⟨a1, _, a3⟩ := Wide.dist_drift (freed_drift p)
      have fx : Push.px (freed p) = Push.px p := by unfold Push.px; rw [freed_same p (by decide), freed_same p (by decide)]
      have fc (i : UInt16) (hi : i ∈ poiseL) : freed p i = r i := (freed_same p ((by decide : ∀ i ∈ poiseL, i ≠ 0x0E) i hi)).trans (pp i hi)
      have D' (u : Steer.Fresh (freed p)) : Drifting n (freed p) :=
        (D (P.fresh ((fc _ (by decide)).symm.trans u.1))).same fun i hi => fc i (by revert i; decide)
      have x : placeR r' ≤ placeR (freed p) + 640 ∨ Rimmed (freed p) r' := by
        have x := G ((pr _ (by decide) (by decide) (by decide)).symm.trans z)
        unfold Rimmed at x ⊢
        rw [a1, a3, fx, e, e', px]; exact x
      have late : placeR r' < 723712 + 128 * ((n : Int) + 1) := by
        unfold Short at S
        split at S <;> omega
      exact (P.same fc).drift_moves Q D' F (freed_does p) ((freed_same p (by decide)).trans z) (m.freed St ne) L (by omega) (by omega) x (by omega) late
    · have one : r 0x70B = 1 := (pr _ (by decide) (by decide) (by decide)).symm.trans m.size
      have L : Lets d r' := lets_of left reads eA (fun i hi _ => (sd i hi).symm) fun _ => hs
      have back := sized_back hw W f m
      have dp : drop p = drop r := drop_same fun i hi => pp i (by revert i; decide)
      have D' (u : Steer.Fresh p) : Drifting n p := (D (P.fresh ((pp _ (by decide)).symm.trans u.1))).same fun i hi => pp i (by revert i; decide)
      have t := T one
      exact (P.same pp).drift_sizes Q D' F m L (by omega) (by omega) (by rw [e, dp]; exact back.imp id fun ⟨x, y⟩ => ⟨x, fun k => E k y⟩) (by omega) (by omega)

#print axioms Rolled.drifts
#print axioms Poise.drift_moves
#print axioms Poise.drift_sizes
end Smb.Level.Surface.Perched

import Smb.Level.Surface.EightFit

/-!
# A frame in which nothing of him moves

`still_tick`: from normal control at any place, a tick that ends in normal control and has not moved `$09` has changed none of the cells `all`: his, the map around the pole, the enemies.
Any other tick moves `$09`. Nothing is asked of the map. `Fitted.still`: such a tick keeps `Fitted k n`, for `k` = 8 too.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Downed)

/-- **`$09` stood still, so all of him did.** -/
theorem still_tick {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (E : Entry late.Between c) (f : Fit7 c.p.ram) (H : Herd n n c.p.ram) (w7 : Rested c.p.ram)
    (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → c'.p.ram 0x09 = c.p.ram 0x09 → ∀ a ∈ all, c'.p.ram a = c.p.ram a := by
  have m := E.ram.mem
  refine fun k c' t => ((late_tick (R := fun r r' => r' 0x0E = 8 → r' 0x09 = r 0x09 → ∀ a ∈ all, r' a = r a) E fun d h' hf e => ?_).2 k c' t).2.ram.2
  rw [← e] at m f H w7 e8 z z7 z6
  refine (cross_low h' hf (by rw [e]; exact E.ram.two) m f e8 z z7 z6).bind fun c1 k => ?_
  rcases k with ⟨k, _⟩ | ⟨s, x, _⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ _ => k.same⟩
  refine Thru.drop ((Falling.collide_run Falling.run_checked x.here (behind_of x.stack x.steer)).bind fun c2 ⟨h, b, sv, C⟩ => ?_)
  have sr (i : UInt16) (hi : i ∈ saved) : c2.p.ram i = d.p.ram i := (sv i hi).trans (x.base i hi)
  have Hd := C.herd (H.same x.held)
  have gone (e : c2.p.ram 0x0E = 3 ∨ c2.p.ram 0x0E = 4 ∨ c2.p.ram 0x0E = 6) :
      Thru late.spec V c2 (late.Ran (fun r r' => r' 0x0E = 8 → r' 0x09 = r 0x09 → ∀ a ∈ all, r' a = r a) d.p.ram) := by
    refine (else_half hn e h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun e' => ?_⟩
    rcases R.rel.2 with o | ⟨o | ⟨_, o⟩, _⟩
    · exact absurd e' o.1.ne
    · rw [← o, e'] at e; exact absurd e (by decide)
    · rw [e'] at o; exact absurd o (by decide)
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have w8 : Armed c2.p.ram := armed_of w7 ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
    refine (half_after hn hn h b Hd e ((two _ (by simp)).trans x.eight.2) w8).mono fun _ R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun _ nine => ?_⟩
    exact (Smb.Level.Pipe.up_one nine ((R.rel.2.trans (fast _ (by decide))).trans x.turn)).elim
  · exact gone (.inl e)
  · exact gone (.inr (.inr e))
  · exact gone (.inr (.inl e))

private theorem foe_all : ∀ i ∈ allKept.held, i ∈ all := by
  have : (allKept.held.all fun i => all.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi

variable {k n : Nat} {c c' : Plan.Core}

/-- **`Fitted` behind a frame in which nothing moves.** -/
theorem Fitted.still (hn : n ≤ 5000) (h : Fitted k n c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (nine : c'.p.ram 0x09 = c.p.ram 0x09) : Fitted k n c' := by
  obtain ⟨E, f, R, L⟩ := h
  have same := still_tick hn E.entry f.toFit7 E.herd E.rested E.does E.size E.free E.small 1 c' t e8 nine
  have en : Entry late.Between c' := by
    have y := (late_tick (R := fun _ _ => True) E.entry fun d h' hf e => by
      have k := Falling.sound_body Falling.run_checked Falling.later Falling.later_else hn h' hf (by rw [e]; exact E.entry.ram.two) (by rw [e]; exact E.entry.ram.mem)
        (by rw [e]; exact ⟨⟨f.airy, f.state⟩, ⟨E.does, E.free, E.size⟩, E.rested⟩) (by rw [e]; exact E.herd)
      exact k.mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, True.intro⟩).2 1 c' t
    exact { y.2 with ram := y.2.ram.1 }
  have s := of_all same
  have al := s.alike
  have kc (i : UInt16) (hi : i ∈ cells) : c'.p.ram i = c.p.ram i := same i (all_cell hi)
  have p : placeR c'.p.ram = placeR c.p.ram := place_same al.2
  have dn {j : Foe} (hj : j = 0 ∨ j = 1) : Downed j c.p.ram → Downed j c'.p.ram :=
    Falling.Untouched.downed hj fun i hi => same i (foe_all i (List.mem_append_left _ hi))
  refine ⟨⟨en, E.herd.same fun i hi => same i (foe_all i hi), E.trail.paused al, ?_, (kc _ (by decide)).trans E.does, (kc _ (by decide)).trans E.free,
    (kc _ (by decide)).trans E.small, (kc _ (by decide)).trans E.size, by rw [p]; exact E.low, by rw [p]; exact E.high⟩, f.same s, R.same s, L.paused al⟩
  unfold Rested; rw [same 0x791 (all_tick (by decide))]
  exact E.rested.imp id (.imp id fun ⟨a, b, d⟩ => ⟨a, dn (.inl rfl) b, dn (.inr rfl) d⟩)

#print axioms still_tick
#print axioms Fitted.still
end Smb.Level.Surface.Steer

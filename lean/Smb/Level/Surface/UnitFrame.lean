import Smb.Level.Surface.UnitHit

/-!
# The first half of a frame of normal control by the pole, in one piece

`steer_frame`: from `$808F` a paused frame ends at `$8178`, with all of `all` as it was; any other gets to the enemies at `$AEF6`. There his cells are what the timers
(`Steered`), `moveRam` (`Moved`) and the collision (`Hit`) make of them. What it asks at the collision is `Site` and `Soft4`; `Moved.site` gives `Site` from the start of the
frame and his place, `soft_of` gives `Soft4` on a path. `steer_path` is the step of the paths, or the grab at `$A4` or higher up.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Bound.SpeedLink (hc speedOk)

/-- From the start of the frame to his routine. -/
structure Steered (r s : Ram) : Prop where
  same : Same r s
  ticks : ∀ a ∈ ticks, s a = lower (r a)

/-- His routine, up to the collision. -/
structure Moved (s q : Ram) : Prop where
  agree : AgreeM q (moveRam s)
  same : ∀ a, a < 0x800 → inRanges moveRanges a = false → q a = s a

/-- What the frame does up to the enemies: `r` before it, `e` at `$AEF6`. -/
structure Struck (r e : Ram) : Prop where
  his : ∃ s q v, Steered r s ∧ Moved s q ∧ Hit q v ∧ ∀ a ∈ all, e a = v a
  foes : ∀ a ∈ foes, e a = r a
  map : ∀ a ∈ mapCells, e a = r a
  stomp : e 0x791 = lower (r 0x791)

/-- At the enemies. -/
structure Reached (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  struck : Struck r c.p.ram

private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide
private theorem foes_out : ∀ a ∈ foes ++ mapCells, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by
  have : ((foes ++ mapCells).all fun a => decide (a < 0x800) && !inRanges moveRanges a && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
theorem foe_cell {a : UInt16} (h : a ∈ foes) : a ∈ cells := List.mem_append_right _ h
theorem map_cell {a : UInt16} (h : a ∈ mapCells) : a ∈ cells := List.mem_append_left _ (List.mem_append_right _ h)

/-- **From the start of a frame of normal control by the pole to the enemies.** -/
theorem steer_frame {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) (go : ∀ s, Steered c.p.ram s → Steady s)
    (site : ∀ s q, Steered c.p.ram s → Moved s q → Site q ∧ Soft4 q) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ Reached c.p.ram c' := by
  refine (to_routine h hf h2 m st).bind fun c1 k => ?_
  rcases k with k | k
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have s1 : Steered c.p.ram c1.p.ram := ⟨k.same, k.ticks⟩
  have eng : c1.p.ram 0x0E = 8 := by
    rw [k.same _ (by decide)]; simpa [VS.mem] using st (0x0E, .set [8]) (by simp [stSteer])
  refine (Thru.drop (the_move k.here k.stack eng (go _ s1))).bind fun c2 ⟨h2, k2, ag, sm⟩ => ?_
  have m2 : Moved c1.p.ram c2.p.ram := ⟨ag, sm⟩
  obtain ⟨si, so⟩ := site _ _ s1 m2
  refine (Thru.drop (the_hit h2 k2 si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision h3 k3)).mono fun c4 ⟨h4, b, a4, s4⟩ => .inr ⟨h4, b, fun a ha => ?_, ?_⟩
  · have o := saved_out a ha
    exact (s4 a ha).trans ((hm a o.1.1 o.2).trans ((sm a o.1.1 o.1.2).trans (k.saved a ha)))
  · have keep : ∀ a ∈ foes ++ mapCells, a ∈ cells → c4.p.ram a = c.p.ram a := fun a ha hc => by
      have o := foes_out a ha
      exact (a4 a (all_cell hc)).trans ((hm a o.1.1 o.2).trans ((sm a o.1.1 o.1.2).trans (k.same a hc)))
    refine ⟨⟨_, _, _, s1, m2, hit, a4⟩, fun a ha => keep a (List.mem_append_left _ ha) (foe_cell ha),
      fun a ha => keep a (List.mem_append_right _ ha) (map_cell ha), ?_⟩
    rw [a4 _ (all_tick (by decide)), hm _ (by decide) (by decide), sm _ (by decide) (by decide)]
    exact k.ticks _ (by decide)

/-! ## What it asks, from the start of the frame -/

/-- The map and the cells of `Site` that do not move. -/
structure Ground (r : Ram) : Prop where
  low : Base r
  high : Shaft r
  size : r 0x754 ≤ 1
  live : r 0x716 = 0
  engine : r 0x0E = 8
  dry : Fall.Dry r

theorem Site.ground {r : Ram} (s : Site r) : Ground r := ⟨s.low, s.high, s.size, s.live, s.engine, ⟨s.dry, s.spring⟩⟩

private theorem map_in : ∀ a : UInt16, (footing a || shaft a) = true → a ∈ mapCells := by
  have : ∀ n < 65536, (footing n.toUInt16 || shaft n.toUInt16) = true → mapCells.contains n.toUInt16 = true := by native_decide
  intro a h
  have k := this a.toNat a.toNat_lt
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
  simpa using k h

theorem Same.ground {r r' : Ram} (h : Same r r') (g : Ground r) : Ground r' where
  low a ha := (h a (map_cell (map_in a (by rw [ha]; rfl)))).trans (g.low a ha)
  high a ha := by rw [h a (map_cell (map_in a (by rw [ha, Bool.or_true])))]; exact g.high a ha
  size := by rw [h _ (by decide)]; exact g.size
  live := by rw [h _ (by decide)]; exact g.live
  engine := by rw [h _ (by decide)]; exact g.engine
  dry := h.dry g.dry

/-- `$714`: small Mario does not crouch. -/
theorem move_crouch (s : Ram) (z : s 0x754 = 1) : moveRam s 0x714 = 0 := by
  have hq : crouchApply (ctrlInApply s) 0x714 = 0 := by
    have z' : ctrlInApply s 0x754 = 1 := by simpa (config := { decide := true }) [ctrlInApply] using z
    simp (config := { decide := true }) [crouchApply, z']
  have hs : Ram.set (xPhysApply (Smb.Bound.Opening33.source s)) 0x789 0x18 0x714 = 0 :=
    (Ram.set_ne _ _ (by decide)).trans ((Fall.phys_frame _ _ (by decide)).trans ((Fall.jump_frame _ _ (by decide)).trans hq))
  have hr : Smb.Bound.Opening33.raw (Smb.Bound.Opening33.source s) 0x714 = 0 := by
    show Smb.Bound.SpeedPlay.mvConc (xPhysApply (Smb.Bound.Opening33.source s)) 0x714 = 0
    unfold Smb.Bound.SpeedPlay.mvConc
    split
    · exact (onGroundApply_keep _ _ (by decide)).trans hs
    · split
      · exact (jumpSwim_keep _ _ (by decide)).trans hs
      · exact (falling_keep _ _ (by decide)).trans hs
  rw [Stride.moveRam_eq]
  refine Eq.trans ?_ hr
  unfold scrollApply
  simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
  rfl

/-- **`Site` at the collision**: the map stays, and his place is asked for. -/
theorem Moved.site {s q : Ram} (h : Moved s q) (g : Ground s) (screen : q 0xB5 = 1) (page : q 0x6D = 0x0C) (x1 : 0x40 ≤ q 0x86) (x3 : q 0x86 < 0x73) : Site q := by
  have e (a : UInt16) (k : a < 0x800 ∧ inRanges moveRanges a = false) : q a = s a := h.same a k.1 k.2
  have o : ∀ a : UInt16, (footing a || shaft a) = true → a < 0x800 ∧ inRanges moveRanges a = false := fun a ha => (foes_out a (List.mem_append_right _ (map_in a ha))).1
  refine ⟨fun a ha => (e a (o a (by rw [ha]; rfl))).trans (g.low a ha), fun a ha => by rw [e a (o a (by rw [ha, Bool.or_true]))]; exact g.high a ha, page, x1, x3,
    (e _ (by decide)).trans g.dry.spring, by rw [e _ (by decide)]; exact g.size, ?_, (e _ (by decide)).trans g.dry.swim, screen, (e _ (by decide)).trans g.live, (e _ (by decide)).trans g.engine⟩
  have two : s 0x754 = 0 ∨ s 0x754 = 1 := by have := g.size; bv_decide
  rcases two with z | z
  · exact .inr ((e _ (by decide)).trans z)
  · exact .inl ((h.agree _ (by decide)).trans (move_crouch s z))

#print axioms steer_frame
#print axioms Moved.site
end Smb.Level.Surface.Steer

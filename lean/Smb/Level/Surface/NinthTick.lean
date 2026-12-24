import Smb.Level.Surface.NinthLow
import Smb.Level.Surface.NinthTail
import Smb.Level.Surface.EightFit

/-!
# The tick of the ninth frame

`Fitted.ninth`: one tick from `Fitted 8`, behind which he holds the pole: he holds it above `$A2`, or his cells are those of `FairHold`. `TrailBelow.fair` is `grab_fair` at the end
of the path, `lane_tail` takes the three cells to the end of the frame. Nothing is asked of the map.
-/
namespace Smb.Level.Surface.Eighth
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Halt

theorem lane_trip {r r' : Ram} (t : Trip true true modeL (effs2 tailL) r r') : ∀ a ∈ lane3, r' a = r a := by
  refine Trip.inv (fun x => ∀ a ∈ lane3, x a = r a) (fun m' hm x y k h => ?_) (fun s hs x y k g => ?_) t fun _ _ => rfl
  · simp only [effs2, tailL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact fun a ha => (k.1 a ha).trans (h a ha)
  · have hit {x y : Ram} (k : Play.Struck [9, 0xA, 0xB, 0xC] x y) (g : ∀ a ∈ lane3, x a = r a) : ∀ a ∈ lane3, y a = r a :=
      fun a ha => ((Play.struck k).1.own a (by revert a; decide)).trans (g a ha)
    simp only [effs2, tailL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hit k g
    · exact hit k g
    · obtain ⟨F, hF, _, _, _, _, same⟩ : Did footFam x y := k
      obtain rfl := List.mem_singleton.1 hF
      exact fun a ha => (same a (by revert a; decide) (by revert a; decide)).trans (g a ha)
    · exact fun a ha => (k.2 a ha).trans (g a ha)

attribute [local irreducible] late last in
/-- **From the enemies to the end of the frame, on the pole**, `$45`, `$400` and `$700` stay. -/
theorem lane_tail {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (z : c.p.ram 0x0E = 4) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ ∀ a ∈ lane3, c'.p.ram a = c.p.ram a := by
  have k : Has (elseB 4).cells c.p.ram := fun d hd => by
    rcases List.mem_cons.1 (show d ∈ (0x0E, VS.set [4]) :: bodyC from hd) with rfl | hd
    · simp [VS.mem, z]
    · exact b d hd
  have f : last.Fit (elseB 4) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) tailL _ _ _ _ tail_l4 (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      simp only [tailL, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, lane_trip t⟩
  | fit l e => cases e

end Smb.Level.Surface.Eighth

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Eighth (lane3 lane_tail)

variable {n : Nat} {r r' s q : Ram}

/-- **The low grabs of the ninth frame of a path** that started from below pixel 3152.7. -/
theorem TrailBelow.fair (h : TrailBelow 807088 8 r) (e : Alike r s) (g : Grabs s q) (low : 0xA2 ≤ sideInput q 0xCE) : FairHold q := by
  obtain ⟨w, p, b, f, l⟩ := h.at_routine e
  have pk (i : Nat) (hi : i < 8) : (if i = 8 then q else p i) = p i := ite_eq_right (by omega)
  have k := grab_fair (w := w) (p := fun i => if i = 8 then q else p i) b.1 b.2 (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (by rw [l]; exact g.moves)
    (by rw [l]; exact g.air) (by rw [l]; exact g.ground) (by simp only [ite_true]; exact g.site) (by simp only [ite_true]; exact g.holds)
    (by simp only [ite_true]; exact low)
  · simpa only [ite_true] using k
  · by_cases z : i = 8
    · subst z; simp only [ite_true, l]; exact g.sink
    · simp only [z, ite_false]; exact (f i (by omega)).sink
  · simp only [pk i hi]; exact (f i hi).keep
  · simp only [pk i hi]; exact (f i hi).frame

theorem _root_.Smb.Level.Surface.Soon.FairHold.same (h : FairHold q) (e : ∀ a ∈ lane3, r a = q a) : FairHold r := by
  unfold FairHold; rw [e 0x45 (by decide), e 0x400 (by decide), e 0x700 (by decide)]; exact h

/-- **What is said of the end of the ninth frame.** -/
def Grab9 (r' : Ram) : Prop := r' 0x0E = 4 ∨ r' 0x0E = 5 → r' 0xCE < 0xA2 ∨ FairHold r'

theorem Grab9.of_ne (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : Grab9 r' := fun k => (k.elim h.1 h.2).elim
theorem Grab9.hurt (h : Hurt r') : Grab9 r' := by
  have o := h.1
  unfold Hits.Out at o
  exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩

/-- **From the enemies to the end of the ninth frame.** -/
theorem At8.ninth (hn : n ≤ 401) {c : Plan.Core} (L : TrailBelow 807088 8 r) (x : At8 n r c) :
    Thru late.spec V c (late.Ran (fun _ r' => Grab9 r') r) := by
  cases x.how with
  | goes s q same real size free small armed right held low high =>
    obtain ⟨m, g⟩ := right
    refine (goes_half (fun hn h b H g => Hits.half_path hn hn h b H g) hn x.here x.body x.herd g size free small armed real).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | w⟩ := R.rel
    · exact .hurt w
    · exact .of_ne (by rw [w.does]; decide)
  | grabs s q same does height at_ kept =>
    refine (Thru.both (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does) (lane_tail x.here x.body does) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, own⟩ =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | ⟨_, ce⟩⟩ := R.rel
    · exact .hurt w
    intro _
    rcases u8_split (sideInput q 0xCE) 0xA2 with a | a
    · exact .inl (by rw [ce, height]; exact a)
    · have g := at_.resolve_right fun k => (u8_absurd k a).elim
      exact .inr ((L.fair same.alike g a).same fun i hi => (own i hi).trans (kept i hi))
  | leaves does =>
    have he : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6 := does.imp id .inr
    refine (else_half (by omega) he x.here x.body x.herd rfl).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | ⟨w | ⟨w, _⟩, _⟩⟩ := R.rel
    · exact .hurt w
    · exact .of_ne (by rw [w]; rcases does with e | e <;> rw [e] <;> decide)
    · rw [w] at does; exact absurd does (by decide)

/-- Short of the pole he does not hold it. -/
theorem Crossing.short9 (hn : n ≤ 401) {c : Plan.Core} (x : Crossing r s c) (w : Rested r) (H : Herd n n r) (p : Short c.p.ram) :
    Thru late.spec V c (late.Ran (fun _ r' => Grab9 r') r) := by
  have one : Thru late.spec V c (late.Ran (fun _ _ => True) r) := by
    refine (Falling.collide_run Falling.run_checked x.here (behind_of x.stack x.steer)).bind fun c2 ⟨h, b, sv, C⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : c2.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone (e : c2.p.ram 0x0E = 3 ∨ c2.p.ram 0x0E = 4 ∨ c2.p.ram 0x0E = 6) : Thru late.spec V c2 (late.Ran (fun _ _ => True) r) :=
      (else_half (by omega) e h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), True.intro⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have w8 : Armed c2.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
      exact (half_after (by omega) (by omega) h b Hd e ((two _ (by simp)).trans x.eight.2) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), True.intro⟩
    · exact gone (.inl e)
    · exact gone (.inr (.inr e))
    · exact gone (.inr (.inl e))
  exact (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩

/-- **The body of the ninth frame.** -/
theorem body9 (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit8 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) (w : Rested c.p.ram)
    (H : Herd n n c.p.ram) (L : TrailBelow 807088 8 c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) :
    Thru late.spec [] c (late.Ran (fun _ r' => Grab9 r') c.p.ram) := by
  refine (cross8 h hf h2 m f e8 z z7 z6).bind fun c1 k => ?_
  rcases k with k | ⟨s, x⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post8 f m e8 w H lo (by omega) p).bind fun c2 ⟨M, _⟩ => Thru.drop (M.ninth hn L)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky8 f m e8 w H lo (by omega) zero).bind fun c2 ⟨M, _⟩ => M.ninth hn L)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short9 hn w H ⟨by omega, l⟩)

/-- **The tick in which he takes the pole in the ninth frame**: above `$A2`, or `FairHold` behind it. -/
theorem Fitted.ninth {c c' : Plan.Core} {m : Nat} (hn : n ≤ 401) (h : Fitted 8 n c) (t : Tick oneOne c m c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    c'.p.ram 0xCE < 0xA2 ∨ FairHold c'.p.ram := by
  obtain ⟨E, f, _, L⟩ := h
  have lo := E.low
  have hi := E.high
  have en := E.entry.ram
  refine ((late_tick (R := fun _ r' => Grab9 r') E.entry fun d h' hf e => ?_).2 m c' t).2.ram.2 on
  exact body9 hn h' hf (by rw [e]; exact en.two) (by rw [e]; exact en.mem) (by rw [e]; exact f) (by rw [e]; exact E.does) (by rw [e]; exact E.size)
    (by rw [e]; exact E.free) (by rw [e]; exact E.small) (by rw [e]; exact E.rested) (by rw [e]; exact E.herd) (by rw [e]; exact L) (by rw [e]; omega) (by rw [e]; omega)

#print axioms Eighth.lane_tail
#print axioms TrailBelow.fair
#print axioms Fitted.ninth
end Smb.Level.Surface.Steer

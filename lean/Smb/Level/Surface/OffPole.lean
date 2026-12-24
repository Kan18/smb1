import Smb.Level.Surface.HaltFrame
import Smb.Level.Surface.HaltTail8
import Smb.Level.Surface.HitHalf
import Smb.Level.Surface.UnitTrailTick
import Smb.Level.Surface.UnitNine

/-!
# Off the pole: the enemies may touch him

By the pole a frame of the path has his cells as the collision left them (`Soon.Frame.back`), so nothing may touch him there. Off the pole the path wants his place, his height
and his page only: a stomp, which sets `$9F`, does no harm, and anything else that touches him interrupts him (`Out`). So nothing need be said there of where the enemies are.

His place is from the check `halt_tail8`, which is made for any contact of a small Mario; the rest is `slots_hit`, `tail_hit` and `nine_kept`.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Soon
open Smb.Level.Surface.Falling (Downed)
open Smb.Level.Surface.Hits (After)

variable {r r' r'' s q : Ram}

/-- What the path sees of him off the pole. -/
def offCells : List UInt16 := [0xB5, 0xCE, 0x416, 0x6D, 0x86, 0x400]

/-- **Off the pole only his place, height and page count.** -/
theorem Real.then_off (h : Real s q r') (off : ¬ NearPole q) (e : ∀ i ∈ offCells, r'' i = r' i) : Real s q r'' where
  sink := h.sink
  keep := by
    have t : tall r'' = tall r' := by unfold tall; rw [e 0xB5 (by decide), e 0xCE (by decide), e 0x416 (by decide)]
    rw [t]; exact h.keep
  frame a b := by
    have f := h.frame a b
    have p : placeR r'' = placeR r' := by unfold placeR; rw [e 0x6D (by decide), e 0x86 (by decide), e 0x400 (by decide)]
    exact ⟨f.moves, f.move, f.site, fun n => absurd n off, by rw [p]; exact f.gain, by rw [p]; exact f.push⟩

/-! ## His place, from the enemies to the end -/

/-- The enemies' half, for a small Mario in normal control. -/
structure Stays (r r' : Ram) : Prop where
  /-- His place and speeds, whatever happens. -/
  own : ∀ a ∈ mine, r' a = r a
  nine : r' 0x09 = r 0x09
  free : r' 0x0E = 8 → r' 0x747 = 0
  small : r' 0x0E = 8 → r' 0x756 = 0

/-- What `Trip.inv` carries. -/
private def Carry (r x : Ram) : Prop := (∀ a ∈ mine ++ [9], x a = r a) ∧ (x 0x0E = 8 → x 0x747 = 0)

private theorem carry_same {x y : Ram} (h : Carry r x) (e : ∀ a ∈ mine ++ [9, 0x0E, 0x747], y a = x a) : Carry r y :=
  ⟨fun a ha => (e a (by revert a; decide)).trans (h.1 a ha), fun k => (e _ (by decide)).trans (h.2 ((e _ (by decide)).symm.trans k))⟩

private theorem carry_foes {ex : List UInt16} {lo : Cells} {x y : Ram} (k : (Play.foes ex lo).Still x y) (h : Carry r x) : Carry r y := by
  have f := foes_quiet k
  refine carry_same h fun a ha => ?_
  rcases List.mem_append.1 ha with ha | ha
  · exact f.drift.own a ha
  · exact f.keep a (List.mem_append_left _ ha)

private theorem carry_struck {vs : List UInt8} (n : 8 ∉ vs) {x y : Ram} (k : Play.Struck vs x y) (h : Carry r x) : Carry r y := by
  obtain ⟨d, _, e, _, z⟩ := Play.struck k
  refine ⟨fun a ha => ?_, fun e8 => absurd (e8 ▸ e) n⟩
  rcases List.mem_append.1 ha with m | m
  · exact (d.own a m).trans (h.1 a ha)
  · exact (z a (by revert a; decide)).trans (h.1 a ha)

private theorem carry_slide {x y : Ram} (k : Halt.slideJ.eff x y) (h : Carry r x) : Carry r y := by
  obtain ⟨e, o⟩ := Halt.wrote k
  exact ⟨fun a ha => (o a (by revert a; decide) (by revert a; decide)).trans (h.1 a ha), fun e8 => by rw [e] at e8; cases e8⟩

theorem stays_trip (t : Trip true true openMode (effs2 Halt.tailS) r r') (z : r 0x747 = 0) : Stays r r' := by
  have w : Carry r r' := by
    refine Trip.inv (Carry r) (fun m' hm x y k h => ?_) (fun s hs x y k h => ?_) t ⟨fun _ _ => rfl, fun _ => z⟩
    · simp only [effs2, Halt.tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact carry_foes k h
    · simp only [effs2, Halt.tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact carry_struck (vs := [9, 0xB]) (by decide) k.1 h
      · exact carry_struck (vs := [0xB]) (by decide) k h
      · exact carry_slide k h
      · have k : y = x := k.1
        subst k; exact h
      · exact carry_same h fun a ha => k.2 a (by revert a; decide)
  have fact : ∃ y : Ram, (∃ l ∈ Halt.altsS, ∀ c ∈ l, c.2.mem (y c.1) = true) ∧ r' 0x756 = y 0x756 ∧ r' 0x0E = y 0x0E := by
    rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> exact alts_tail t
  refine ⟨fun a ha => w.1 a (List.mem_append_left _ ha), w.1 _ (by decide), w.2, fun e => ?_⟩
  obtain ⟨y, ⟨l, hl, k⟩, e6, eE⟩ := fact
  simp only [Halt.altsS, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact e6.trans (by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl))
  · have k := k _ (List.mem_singleton.2 rfl)
    rw [← eE, e] at k; exact absurd k (by decide)

attribute [local irreducible] late last in
/-- **The enemies' half as a trip**, for a small Mario in normal control. `Halt.tail_ends` reads from the same trip how a frame ends that stops him. -/
theorem open_tail {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0)
    (z6 : c.p.ram 0x756 = 0) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Trip true true openMode (effs2 Halt.tailS) c.p.ram c'.p.ram := by
  obtain ⟨hint, ok⟩ := Halt.halt_tail8
  have k : Has (Halt.endS 8).cells c.p.ram := fun d hd => by
    simp only [Halt.endS, tailBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e]
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · simp [VS.mem, z]
    · simp [VS.mem, z7]
    · simp [VS.mem, z6]
    · exact b _ (by simp [bodyC])
  have f : last.Fit (Halt.endS 8) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) Halt.tailS _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial Halt.tail_need _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, t⟩
  | fit l e => cases e

/-- **His place from the enemies to the end of the frame, with any contact.** -/
theorem stays {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0)
    (z6 : c.p.ram 0x756 = 0) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Stays c.p.ram c'.p.ram :=
  (open_tail h b e z z7 z6).mono fun _ ⟨p, t⟩ => ⟨p, stays_trip t z7⟩

/-! ## The second half -/

/-- `$791` at the enemies, as `slots_hit` asks for it. -/
def Armed (r : Ram) : Prop := r 0x791 = 0 ∨ (r 0x791 = 1 ∧ Downed 0 r ∧ Downed 1 r)
/-- `$791` between two frames, as `Falling.Sound` has it: the next frame counts it down to `Armed`. -/
def Rested (r : Ram) : Prop := r 0x791 = 0 ∨ r 0x791 = 1 ∨ (r 0x791 = 2 ∧ Downed 0 r ∧ Downed 1 r)

/-- **Any contact**: the slots, what has been done to him, and the clock. -/
theorem half_after {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0)
    (w : Armed c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => (Herd (n0 + 1) (n1 + 1) r' ∧ After r r') ∧ r' 0x09 = r 0x09) c.p.ram) :=
  (Thru.both ((Hits.slots_hit h0 h1 h b H e w).bind fun _ g => Hits.tail_hit e z g) (nine_kept h b e) (List.mem_singleton.2 rfl)
    (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun _ ⟨R, _, n⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel, n⟩

theorem after_rested (h : After r r') (w : Armed r) : Hits.Out r' ∨ Rested r' := by
  rcases h with h | h | h | ⟨h, d⟩
  · exact .inl h
  · refine .inr ?_
    unfold Rested; rw [h 0x791 (by decide)]
    exact w.imp_right fun a => .inl a.1
  · exact .inr (.inr (.inl h.count))
  · exact .inr (.inr (.inr ⟨h.count, d⟩))

/-- He is still in normal control. `$9F`, `$433` and `$791` may have changed. -/
structure Passed (r r' : Ram) : Prop where
  does : r' 0x0E = 8
  rest : ∀ a ∈ Hits.rest, r' a = r a
  own : ∀ a ∈ mine, r' a = r a
  small : r' 0x756 = 0

theorem after_rest (h : After r r') (e : r' 0x0E = 8) : ∀ a ∈ Hits.rest, r' a = r a := by
  rcases h with h | h | h | ⟨h, _⟩
  · exact absurd e h.ne
  · exact fun a ha => h a (by revert a; decide)
  · exact h.rest
  · exact h.rest

theorem Passed.off (h : Passed r r') : ∀ i ∈ offCells, r' i = r i := fun i hi => by
  have k : ∀ i ∈ offCells, i ∈ Hits.rest ∨ i ∈ mine := by decide
  exact (k i hi).elim (h.rest i) (h.own i)

theorem after_passed (h : After r r') (S : Stays r r') (e : r 0x0E = 8) : Hits.Out r' ∨ Passed r r' := by
  have g (e8 : r' 0x0E = 8) : Hits.Out r' ∨ Passed r r' := .inr ⟨e8, after_rest h e8, S.own, S.small e8⟩
  rcases id h with k | k | k | ⟨k, _⟩
  · exact .inl k
  · exact g ((k _ (by decide)).trans e)
  · exact g ((k.rest _ (by decide)).trans e)
  · exact g ((k.rest _ (by decide)).trans e)

/-- **Any contact, for a small Mario**: something has interrupted him, or the path sees nothing of it off the pole. -/
theorem half_off {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0)
    (w : Armed c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ r' 0x09 = r 0x09 ∧ After r r' ∧ (Hits.Out r' ∨ Passed r r')) c.p.ram) :=
  (Thru.both (half_after h0 h1 h b H e z w) (stays h b e z z7 z6) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono
    fun _ ⟨R, _, S⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1.1, R.rel.2, R.rel.1.2, after_passed R.rel.1.2 S e⟩

/-! ## One frame -/

/-- **How a step of the path off the pole ends**, whatever he touches. -/
structure OffTurn (n : Nat) (r s q r' : Ram) : Prop where
  herd : Herd (n + 1) (n + 1) r'
  turn : r' 0x09 = r 0x09 + 1
  rested : Hits.Out r' ∨ Rested r'
  how : Hits.Out r' ∨ (r' 0x0E = 8 ∧ Real s q r' ∧ r' 0x747 = 0 ∧ r' 0x756 = 0 ∧ r' 0x70B = 0)

/-- **From the enemies to the end of a frame off the pole.** Nothing is asked of where the enemies or a power-up are. -/
theorem Midst.off {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (k : Midst r c) (H : Herd n n r) (does : c.p.ram 0x0E = 8) (real : Real s q c.p.ram) (off : ¬ NearPole q)
    (z : c.p.ram 0x70B = 0) (w : Armed c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => OffTurn n r s q r') r) :=
  (half_off hn hn k.here k.body (k.herd n H) does z k.free k.small w).mono fun _ R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), R.rel.1, R.rel.2.1.trans k.turn, after_rested R.rel.2.2.1 w, R.rel.2.2.2.imp_right fun p =>
      ⟨p.does, real.then_off off p.off, (p.rest _ (by decide)).trans k.free, p.small, (p.rest _ (by decide)).trans z⟩⟩

end Smb.Level.Surface.Steer

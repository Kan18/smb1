import Smb.Level.Surface.OffPole
import Smb.Level.Surface.HitElse
import Smb.Level.Surface.EightTail3
import Smb.Level.Surface.EightTail4
import Smb.Level.Surface.EightTail6

/-!
# From the enemies to the end of a frame by the pole, without the coins and the game time

`else_half`: with `$0E` 3, 4 or 6 at the enemies it is so at the end (or 5, at the foot of the pole) and `$CE` is as it was, or something has hit him and `$747` = `$FF`.
`goes_half`: in normal control, a step of the path stays one, or something has hit him and `$747` = `$FF`. What the enemies leave alone when none of them reaches him is an argument, of
the form of `Hits.half_path`.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Soon
open Smb.Level.Surface.Eighth

variable {r r' s q : Ram}

/-- Something has interrupted him in this frame, and the timer of the interruption is full. -/
def Hurt (r : Ram) : Prop := Hits.Out r ∧ r 0x747 = 0xFF

/-! ## In normal control -/

private def Full (x : Ram) : Prop := x 0x0E = 8 ∨ x 0x0E = 5 ∨ x 0x747 = 0xFF

theorem full_trip (t : Trip true true openMode (effs2 Halt.tailS) r r') (e : r 0x0E = 8) (o : Hits.Out r') : r' 0x747 = 0xFF := by
  have go {ex : List UInt16} {lo : Cells} {x y : Ram} (k : (Play.foes ex lo).Still x y) (h : Full x) : Full y := by
    have f := (foes_quiet k).keep
    unfold Full; rw [f 0x0E (by simp), f 0x747 (by simp)]; exact h
  have w : Full r' := by
    refine Trip.inv Full (fun m' hm x y k h => ?_) (fun s hs x y k h => ?_) t (.inl e)
    · simp only [effs2, Halt.tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact go k h
    · simp only [effs2, Halt.tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (Play.struck k.1).2.2.2.1)
      · exact .inr (.inr (Play.struck k).2.2.2.1)
      · exact .inr (.inl (Halt.wrote k).1)
      · have k : y = x := k.1
        subst k; exact h
      · unfold Full; rw [k.2 0x0E (by decide), k.2 0x747 (by decide)]; exact h
  rcases w with e | e | e
  · exact absurd e o.ne
  · unfold Hits.Out at o; rw [e] at o; exact absurd o (by decide)
  · exact e

/-- How a step of the path ends. -/
structure Going (s q r r' : Ram) : Prop where
  turn : r' 0x09 = r 0x09
  does : r' 0x0E = 8
  real : Real s q r'
  rested : Rested r'
  free : r' 0x747 = 0
  small : r' 0x756 = 0
  size : r' 0x70B = 0
  place : placeR r' = placeR r
  alike : Alike r r'
  own : ∀ a ∈ mine, r' a = r a

/-- **A step of the path, from the enemies to the end of the frame.** `half` has the form of `Hits.half_path`. -/
theorem goes_half
    (half : ∀ {n : Nat} {m : UInt16} {c : Plan.Core}, n ≤ 401 → Here 0xAEF6 0xF9 .top c → Has bodyC c.p.ram → Herd n n c.p.ram → Right m c.p.ram →
      Thru late.spec V c (late.Ran (fun r r' => Herd (n + 1) (n + 1) r' ∧ r' 0x09 = r 0x09 ∧
        (Hits.Out r' ∨ (r' 0x0E = 8 ∧ ∀ i ∈ 0xB5 :: Soon.pathCells, r' i = r i))) c.p.ram))
    {n : Nat} (hn : n ≤ 401) {m : UInt16} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Right m c.p.ram)
    (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) (w : Armed c.p.ram) (real : Real s q c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n + 1) (n + 1) r' ∧ (Hurt r' ∨ Going s q r r')) c.p.ram) := by
  refine (Thru.both (Thru.both (half_off (by omega) (by omega) h b H g.does z z7 z6 w) (half hn h b H g) (List.mem_singleton.2 rfl)
    (fun _ R => R.here.pc) (fun _ R => R.here.pc)) (open_tail h b g.does z z7 z6) (List.mem_singleton.2 rfl) (fun _ R => R.1.here.pc) (fun _ x => x.1)).mono
    fun c' ⟨⟨R, P⟩, _, t⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  obtain ⟨_, nine, af, pass⟩ := R.rel
  obtain ⟨herd, _, path⟩ := P.rel
  refine ⟨herd, ?_⟩
  have out (o : Hits.Out c'.p.ram) : Hurt c'.p.ram := ⟨o, full_trip t g.does o⟩
  rcases pass with o | p
  · exact .inl (out o)
  rcases path with o | ⟨e8, path⟩
  · exact .inl (out o)
  rcases after_rested af w with o | rest
  · exact .inl (out o)
  have al : Alike c.p.ram c'.p.ram := ⟨path _ List.mem_cons_self, fun i hi => path i (List.mem_cons_of_mem _ hi)⟩
  exact .inr ⟨nine, e8, real.then al, rest, (p.rest _ (by decide)).trans z7, p.small, (p.rest _ (by decide)).trans z, place_same al.2, al, p.own⟩

/-! ## On the pole, in a pipe or in a hole -/

/-- `$0E` is `e` at the enemies. -/
def Leaving (e : UInt8) (r r' : Ram) : Prop := (r' 0x0E = e ∨ (e = 4 ∧ r' 0x0E = 5)) ∧ r' 0xCE = r 0xCE

theorem else_trip {e : UInt8} (t : Trip true true mode3 (effs2 tailG) r r') (z : r 0x0E = e) : Hurt r' ∨ Leaving e r r' := by
  have go {x y : Ram} (k : ∀ a ∈ Eighth.three, y a = x a) (h : Hurt x ∨ Leaving e r x) : Hurt y ∨ Leaving e r y := by
    unfold Hurt Leaving Hits.Out; rw [k 0x0E (by decide), k 0x747 (by decide), k 0xCE (by decide)]; exact h
  refine Trip.inv (fun x => Hurt x ∨ Leaving e r x) (fun m' hm x y k h => ?_) (fun s hs x y k g => ?_) t (.inr ⟨.inl z, rfl⟩)
  · simp only [effs2, tailG, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact go k.1 h
  · have hit {x y : Ram} (k : Play.Struck [9, 0xA, 0xB, 0xC] x y) : Hurt y := by
      obtain ⟨_, _, a, b, _⟩ := Play.struck k
      refine ⟨?_, b⟩
      unfold Hits.Out
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with a | a | a | a <;> rw [a] <;> decide
    simp only [effs2, tailG, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact .inl (hit k)
    · exact .inl (hit k)
    · obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, same⟩ : Did footFam x y := k
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hp
      obtain rfl := List.mem_singleton.1 hl
      have x4 : x 0x0E = 4 := by simpa [VS.mem] using pre _ (List.mem_singleton.2 rfl)
      have y5 : y 0x0E = 5 := by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)
      rcases g with ⟨o, _⟩ | ⟨w, ce⟩
      · unfold Hits.Out at o; rw [x4] at o; exact absurd o (by decide)
      · rw [x4] at w
        have e4 : e = 4 := w.elim Eq.symm fun k => k.1
        exact .inr ⟨.inr ⟨e4, y5⟩, (same _ (by decide) (by decide)).trans ce⟩
    · exact go k.2 g

theorem tail_g {e : UInt8} (h : e = 3 ∨ e = 4 ∨ e = 6) : TailG e := by
  rcases h with rfl | rfl | rfl
  · exact tail_g3
  · exact tail_g4
  · exact tail_g6

attribute [local irreducible] late last in
theorem else_tail {e : UInt8} (he : e = 3 ∨ e = 4 ∨ e = 6) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (z : c.p.ram 0x0E = e) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (Hurt c'.p.ram ∨ Leaving e c.p.ram c'.p.ram) := by
  have ok := tail_g he
  have k : Has (elseB e).cells c.p.ram := fun d hd => by
    rcases List.mem_cons.1 (show d ∈ (0x0E, VS.set [e]) :: bodyC from hd) with rfl | hd
    · simp [VS.mem, z]
    · exact b d hd
  have f : last.Fit (elseB e) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) tailG _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, else_trip t z⟩
  | fit l e => cases e

/-- **From the grab, from a pipe or from a hole to the end of the frame.** -/
theorem else_half {n : Nat} (hn : n ≤ 5000) {e : UInt8} (he : e = 3 ∨ e = 4 ∨ e = 6) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n n c.p.ram) (z : c.p.ram 0x0E = e) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n + 1) (n + 1) r' ∧ (Hurt r' ∨ Leaving e r r')) c.p.ram) :=
  (Thru.both (Hits.half_else hn hn h b H (by rw [z]; exact he)) (else_tail he h b z) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono
    fun _ ⟨R, _, x⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, x⟩

#print axioms goes_half
#print axioms else_half
end Smb.Level.Surface.Steer

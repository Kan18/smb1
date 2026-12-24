import Smb.Level.Surface.LaneMove
import Smb.Level.Surface.LaneGo
import Smb.Level.Surface.LaneSoon0
import Smb.Level.Surface.LaneSoon1
import Smb.Level.Surface.LaneSoon2
import Smb.Level.Surface.LaneLast0
import Smb.Level.Surface.LaneLast1
import Smb.Level.Surface.LaneLast2
import Smb.Level.Surface.LaneClimb0
import Smb.Level.Surface.LaneClimb1
import Smb.Level.Surface.LaneClimb2
import Smb.Level.Surface.LaneClimb3
import Smb.Level.Surface.LaneClimb4
import Smb.Level.Surface.LaneClimb5
import Smb.Level.Surface.LaneClimb6
import Smb.Level.Surface.LaneClimb7
import Smb.Level.Surface.LaneClimb8
import Smb.Level.Surface.LaneClimb9

/-!
# His collision with the blocks, and what is known behind it

`Caught r`: a class of his speed (`Gait`) and of his height (`Spot`). `cross`: from `$B15A`, with the box just made (`Boxy`) and his height known (`Up`), to the enemies at `$AEF6`, where `Caught` holds.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Stride

variable {r r' : Ram} {c c' : Plan.Core} {A : Area} {l : Cells}

/-- His height, as `Readied` has it: above the screen, above the floor, or in it and not on the way up. -/
def Up (r : Ram) : Prop := r 0xB5 = 0 ∨ r 0xB5 = 0xFF ∨ r 0xB5 = 1 ∧ ((r 0xCE).toNat < 0xB1 ∨ (r 0xCE).toNat < 0xB5 ∧ (r 0x9F).toNat < 128)

structure Caught (r : Ram) : Prop where
  pace : Pace r
  spot : Spot r

/-- At the enemies, from `r`. -/
structure Behind (A : Area) (r : Ram) (d : Plan.Core) : Prop where
  here : At 0xAEF6 0xF9 d
  flags : d.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem d.p.ram
  body : Has bodyC d.p.ram
  saved : ∀ a ∈ saved, d.p.ram a = r a
  held : ∀ a ∈ heldH, d.p.ram a = r a
  mode : anyV.mem (d.p.ram 0x0E) = true

/-- What is run in one area; `ps` are the places. -/
structure Crosses (A : Area) (ps : List Cells) : Prop where
  lim : A.limitsOk = true
  ext : A.ext.size = 0
  tags : ∀ p ∈ ps, ∀ i, i < 11 → crossOk A p tags[i]! = true
  climbs : ∀ p ∈ ps, ∀ i, i < 7 → ∃ ps' is, p ∈ ps' ∧ i ∈ is ∧ climbOk A ps' is = true
  leave : leaveOk A = true

theorem fit_at {pc : UInt16} {s : UInt8} (h : At pc s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (k : Has l c.p.ram) : A.Fit { extEntry pc s with cells := l } c :=
  ⟨h.code, h.nmiOff, ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, k, m.glob, fun _ _ => rfl⟩, m⟩
theorem at_fit {pc : UInt16} {s : UInt8} (f : A.Fit { extEntry pc s with cells := l } c) : At pc s c ∧ c.p.regs.p &&& 0x3C = 0x24 ∧ Has l c.p.ram :=
  ⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.hold.cells⟩

theorem tags_plain : tags.all (fun q => q.2.all fun l => plain (l ++ bodyC)) = true := by native_decide
theorem ends_plain : plain bodyC = true ∧ plain backS = true := by native_decide
theorem mode_any : ([8, 0xA] : List UInt8).all anyV.mem = true := by native_decide

/-- The three cells of his speed that the collision may write, or rather not. -/
structure Bumped (y d : Ram) : Prop where
  grav : d 0x709 = y 0x709 ∧ d 0x70A = y 0x70A
  speed : d 0x9F = y 0x9F ∨ d 0x9F = 0 ∨ d 0x9F = 1 ∨ d 0x9F = 0xFE
  frac : d 0x433 = y 0x433 ∨ d 0x433 = 0
  high : d 0xB5 = y 0xB5
  box : d 0x4AD = y 0x4AD ∧ d 0x4AF = y 0x4AF
  bits : d 0x3D0 = y 0x3D0

theorem hitV_iff {u : UInt8} : hitV.mem u = true ↔ u = 0 ∨ u = 1 ∨ u = 0xFE := by simp [hitV, VS.mem]
theorem far_same {f : Cells} (hf : f ∈ farC) (h : Has f r) (a : r' 0x4AD = r 0x4AD) (b : r' 0x4AF = r 0x4AF) : Has f r' := by
  refine h.same fun d hd => ?_
  simp only [farC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;> rcases hd with rfl | rfl <;> assumption
theorem far_spot {f : Cells} (hf : f ∈ farC) (h : Has f r) : Spot r := ⟨f, List.mem_append_left _ hf, h⟩
theorem near_spot (h : Has nearC r) : Spot r := ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
theorem land_spot (h : Has landC r) : Spot r := ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
theorem up_spot {u : Cells} (hu : u ∈ upC) (h : Has u r) : Spot r := ⟨u, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)), h⟩

/-- **One of `tags`.** -/
theorem tag_run {ps : List Cells} (C : Crosses A ps) (h : At 0xB15A 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (st : Has stackS c.p.ram)
    (e8 : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) {p : Cells} (hp : p ∈ ps) (kp : Has p c.p.ram) (i : Nat) (hi : i < 11) (k : Has tags[i]!.1 c.p.ram) :
    Thru A.spec V c fun d => Behind A c.p.ram d ∧ Bumped c.p.ram d.p.ram ∧ ∃ l ∈ tags[i]!.2, Has l d.p.ram := by
  have e8' : (VS.set [8, 0xA]).mem (c.p.ram 0x0E) = true := by simpa [VS.mem] using e8
  have f := fit_at h hf m (Has.sort ((has_cons (a := 0x0E) (v := .set [8, 0xA]) e8' has_nil).app (st.app (k.app kp))))
  refine (Area.trip (js := []) C.lim (fun i hi => absurd hi (by rw [C.ext]; exact Nat.not_lt_zero _)) _ _ _ _ (C.tags p hp i hi) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f trivial).mono fun d T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f'⟩ := box
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a1, a2, a3⟩ := at_fit f'
  have ht : tags[i]! ∈ tags := by rw [getElem!_pos tags i (by simpa [tags, farC, upC] using hi)]; exact List.getElem_mem _
  have kd := a3.unsort (List.all_eq_true.1 (List.all_eq_true.1 tags_plain _ ht) l hl)
  have hh : ∀ a ∈ crossed, d.p.ram a = c.p.ram a := t.2.1
  have hc {a : UInt16} (ha : a ∈ ([0xB5, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16)) := hh a (List.mem_append_right _ ha)
  have lo := t.2.2
  refine ⟨⟨a1, a2, f'.mem, kd.right, s, fun a ha => hh a (List.mem_append_left _ ha), ?_⟩, ⟨⟨hc (by simp), hc (by simp)⟩, ?_, ?_, hc (by simp), ⟨hc (by simp), hc (by simp)⟩, hc (by simp)⟩, l, hl, kd.left⟩
  · rcases lo (0x0E, anyV) (by simp [crossF]) with e | e
    · rw [e]; exact List.all_eq_true.1 mode_any _ (by simpa using e8)
    · exact e
  · exact (lo (0x9F, hitV) (by simp [crossF])).imp id hitV_iff.1
  · exact (lo (0x433, .set [0]) (by simp [crossF])).imp id (by simp [VS.mem])

theorem crossed_out : crossed.all (fun a => decide (a < 0x800) && !inRanges crossW a) = true := by native_decide
theorem saved_out : saved.all (fun a => decide (a < 0x800) && !inRanges crossW a) = true := by native_decide

/-- **A frame behind a stomp.** -/
theorem climb_run {ps : List Cells} (C : Crosses A ps) (h : At 0xB15A 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (st : Has stackS c.p.ram)
    (e8 : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) {p : Cells} (hp : p ∈ ps) (kp : Has p c.p.ram) (i : Nat) (hi : i < 7) {q : Cells × List Cells} (hq : q = lowTag i ∨ q = highTag i)
    (k : Has q.1 c.p.ram) :
    Thru A.spec V c fun d => Behind A c.p.ram d ∧ (∀ a ∈ ([0xB5, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16), d.p.ram a = c.p.ram a) ∧ ∃ l ∈ q.2, Has l d.p.ram := by
  obtain ⟨ps', is, h1, h2, ok⟩ := C.climbs p hp i hi
  have e8' : (VS.set [8, 0xA]).mem (c.p.ram 0x0E) = true := by simpa [VS.mem] using e8
  have run := Area.pass ok (q := climbCase p q) (List.mem_flatMap.2 ⟨p, h1, List.mem_flatMap.2 ⟨i, h2, by rcases hq with rfl | rfl <;> simp⟩⟩) h hf
    (Has.sort ((has_cons (a := 0x0E) (v := .set [8, 0xA]) e8' has_nil).app (st.app (k.app kp)))) m
  refine (run.mono_avoid (W := V) fun a ha => List.mem_cons_of_mem _ ha).bind fun c1 ⟨a, l0, hl0, kl⟩ => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl0
  have o {a' : UInt16} (t : (decide (a' < 0x800) && !inRanges crossW a') = true) : c1.p.ram a' = c.p.ram a' := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at t
    exact a.same a' t.1 t.2
  have o1 : ∀ a ∈ crossed, c1.p.ram a = c.p.ram a := fun a ha => o (List.all_eq_true.1 crossed_out a ha)
  have o2 : ∀ a ∈ saved, c1.p.ram a = c.p.ram a := fun a ha => o (List.all_eq_true.1 saved_out a ha)
  have mo : anyV.mem (c1.p.ram 0x0E) = true := kl.left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
  refine (Area.trip (js := []) C.lim (fun i hi => absurd hi (by rw [C.ext]; exact Nat.not_lt_zero _)) _ _ _ _ C.leave (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (fit_at a.here a.flags a.mem kl.left.sort) trivial).mono fun d T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f'⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨a1, a2, a3⟩ := at_fit f'
  have hh : ∀ a ∈ crossed ++ [0x9F, 0xCE, 0x433], d.p.ram a = c1.p.ram a := t.2.1
  have h3 : ∀ a ∈ crossed, d.p.ram a = c.p.ram a := fun a ha => (hh a (List.mem_append_left _ ha)).trans (o1 a ha)
  refine ⟨⟨a1, a2, f'.mem, a3.unsort ends_plain.1, fun a ha => (s a ha).trans (o2 a ha), fun a ha => h3 a (List.mem_append_left _ ha), ?_⟩, fun a ha => h3 a (List.mem_append_right _ ha), l, hl, ?_⟩
  · rcases t.2.2 (0x0E, anyV) (List.mem_singleton.2 rfl) with e | e
    · rw [e]; exact mo
    · exact e
  · refine kl.right.same fun x hx => hh _ ?_
    have : x.1 ∈ ([0xB5, 0xCE, 0x9F, 0x433] : List UInt16) := by
      rcases hq with rfl | rfl <;> simp only [lowTag, highTag, climbOn, onC, fcC, hitC, landed, nearC, List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl | rfl <;>
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl | rfl | rfl <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e <;> rw [e] <;> simp [crossed]

theorem near_iff : Has nearC r ↔ r 0xB5 = 1 ∧ 0xA6 ≤ (r 0xCE).toNat := by
  constructor
  · intro h; exact ⟨by simpa [VS.mem] using h (0xB5, .set [1]) (by simp [nearC]), by simpa [UInt8.le_iff_toNat_le] using mem_bytes.1 (h (0xCE, bytes (0xA6 ≤ ·)) (by simp [nearC]))⟩
  · rintro ⟨a, b⟩; exact has_cons (by simp [VS.mem, a]) (has_cons (mem_bytes.2 (by simpa [UInt8.le_iff_toNat_le] using b)) has_nil)

/-- **His collision.** -/
theorem cross {ps : List Cells} (C : Crosses A ps) (h : At 0xB15A 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (st : Has stackS c.p.ram)
    (e8 : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) {p : Cells} (hp : p ∈ ps) (kp : Has p c.p.ram) (u : Up c.p.ram) (g : Pace c.p.ram) (b : Boxy c.p.ram) :
    Thru A.spec V c fun d => Behind A c.p.ram d ∧ Caught d.p.ram := by
  have run := tag_run C h hf m st e8 hp kp
  have lt := (c.p.ram 0xCE).toNat_lt
  -- wherever he is
  have any : Thru A.spec V c fun d => Behind A c.p.ram d ∧ Bumped c.p.ram d.p.ram ∧ Spot d.p.ram := by
    have far {i : Nat} (hi : i < 11) {f : Cells} (hF : f ∈ farC) (k : Has tags[i]!.1 c.p.ram) (kf : Has f c.p.ram) :
        Thru A.spec V c fun d => Behind A c.p.ram d ∧ Bumped c.p.ram d.p.ram ∧ Spot d.p.ram :=
      (run i hi k).mono fun d ⟨a, z, _⟩ => ⟨a, z, far_spot hF (far_same hF kf z.box.1 z.box.2)⟩
    have sky {i : Nat} (hi : i < 11) (e : tags[i]!.2 = upC) (k : Has tags[i]!.1 c.p.ram) : Thru A.spec V c fun d => Behind A c.p.ram d ∧ Bumped c.p.ram d.p.ram ∧ Spot d.p.ram :=
      (run i hi k).mono fun d ⟨a, z, l, hl, kl⟩ => ⟨a, z, up_spot (e ▸ hl) kl⟩
    have near {i : Nat} (hi : i < 11) (e : tags[i]!.2 = [nearC, landC]) (k : Has tags[i]!.1 c.p.ram) : Thru A.spec V c fun d => Behind A c.p.ram d ∧ Bumped c.p.ram d.p.ram ∧ Spot d.p.ram :=
      (run i hi k).mono fun d ⟨a, z, l, hl, kl⟩ => ⟨a, z, by
        rw [e] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact near_spot kl
        · exact land_spot kl⟩
    have two {f : Cells} (hF : f ∈ farC) : f = farC[0]! ∨ f = farC[1]! := by
      simp only [farC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hF
      exact hF
    rcases u with b0 | bF | ⟨b1, u⟩
    · by_cases y : (c.p.ram 0xCE).toNat < 0xE0
      · have bits := b.sky (.inl ⟨b0, y⟩)
        by_cases z : (c.p.ram 0xCE).toNat = 0
        · exact sky (i := 5) (by decide) rfl (Has.app (l := [(0xB5, .set [0]), (0xCE, .set [0])]) (has_cons (by simp [VS.mem, b0]) (has_cons (by simp [VS.mem, nat_byte z]) has_nil)) bits)
        · refine sky (i := 6) (by decide) rfl (Has.app (l := [(0xB5, .set [0]), (0xCE, bytes fun u => 1 ≤ u && u < 0xE0)]) (has_cons (by simp [VS.mem, b0]) (has_cons (mem_bytes.2 ?_) has_nil)) bits)
          have y1 : 1 ≤ c.p.ram 0xCE := UInt8.le_iff_toNat_le.2 (by simp; omega)
          have y2 : c.p.ram 0xCE < 0xE0 := UInt8.lt_iff_toNat_lt.2 (by simpa using y)
          simp [y1, y2]
      · obtain ⟨f, hF, kf⟩ := b.wrap b0 (Nat.le_of_not_lt y)
        have k0 : Has [(0xB5, .set [0]), (0xCE, bytes (0xE0 ≤ ·))] c.p.ram := has_cons (by simp [VS.mem, b0]) (has_cons (mem_bytes.2 (by simpa [UInt8.le_iff_toNat_le] using Nat.le_of_not_lt y)) has_nil)
        rcases two hF with rfl | rfl
        · exact far (i := 8) (by decide) hF (k0.app kf) kf
        · exact far (i := 9) (by decide) hF (k0.app kf) kf
    · exact sky (i := 7) (by decide) rfl (Has.app (l := [(0xB5, .set [0xFF])]) (has_cons (by simp [VS.mem, bF]) has_nil) (b.sky (.inr bF)))
    · by_cases y : (c.p.ram 0xCE).toNat < 0xA6
      · obtain ⟨f, hF, kf⟩ := b.over b1 y
        have k0 : Has (onC 0 0xA6) c.p.ram := on_iff.2 ⟨b1, Nat.zero_le _, y⟩
        rcases two hF with rfl | rfl
        · exact far (i := 2) (by decide) hF (k0.app kf) kf
        · exact far (i := 3) (by decide) hF (k0.app kf) kf
      · by_cases y' : (c.p.ram 0xCE).toNat < 0xB0
        · exact near (i := 0) (by decide) rfl (on_iff.2 ⟨b1, by omega, y'⟩ : Has (onC 0xA6 0xB0) _)
        · rcases u with u | u
          · refine (run 10 (by decide) (on_iff.2 ⟨b1, by omega, u⟩ : Has (onC 0xB0 0xB1) _)).mono fun d ⟨a, z, l, hl, kl⟩ => ⟨a, z, ?_⟩
            obtain rfl : l = nearC := List.mem_singleton.1 hl
            exact near_spot kl
          · exact near (i := 1) (by decide) rfl ((on_iff.2 ⟨b1, by omega, u.1⟩ : Has (onC 0xB0 0xB5) _).app (l' := [(0x9F, downV)]) (has_cons (half_iff.2 u.2) has_nil))
  have hit {d : Ram} (a : d 0x709 = 0x28 ∧ d 0x70A = 0x28) (v : d 0x9F = 0 ∨ d 0x9F = 1 ∨ d 0x9F = 0xFE) : Pace d := by
    rcases v with v | v | v
    · exact .fall a (by rw [v]; decide)
    · exact .fall a (by rw [v]; decide)
    · exact .slow a (by rw [v]; decide)
  have nine {i : UInt8} {d : Ram} (h : (hitV).mem (d 0x9F) = true) := hitV_iff.1 h
  cases g with
  | lept a => exact any.mono fun d ⟨x, z, s⟩ => ⟨x, .lept (by rwa [z.grav.2]), s⟩
  | new a a' b1 low v =>
    refine (run 4 (by decide) (low_has.2 ⟨b1, low, v⟩ : Has lowNew _)).mono fun d ⟨x, z, l, hl, kl⟩ => ?_
    obtain rfl : l = lowNew := List.mem_singleton.1 hl
    obtain ⟨d1, d2, d3⟩ := low_has.1 kl
    obtain ⟨f, hF, kf⟩ := b.over b1 (by omega)
    exact ⟨x, .new (by rw [z.grav.2, a]) (by rw [z.grav.1, a']) d1 d2 d3, far_spot hF (far_same hF kf z.box.1 z.box.2)⟩
  | fall a v =>
    refine any.mono fun d ⟨x, z, s⟩ => ⟨x, ?_, s⟩
    have a' : d.p.ram 0x709 = 0x28 ∧ d.p.ram 0x70A = 0x28 := by rw [z.grav.1, z.grav.2]; exact a
    rcases z.speed with e | e
    · exact .fall a' (by rwa [e])
    · exact hit a' e
  | fast a v f =>
    refine any.mono fun d ⟨x, z, s⟩ => ⟨x, ?_, s⟩
    have a' : d.p.ram 0x709 = 0x28 ∧ d.p.ram 0x70A = 0x28 := by rw [z.grav.1, z.grav.2]; exact a
    rcases z.speed with e | e
    · refine .fast a' (by rwa [e]) ?_
      rcases z.frac with e' | e' <;> rw [e']
      · exact f
      · decide
    · exact hit a' e
  | slow a v =>
    refine any.mono fun d ⟨x, z, s⟩ => ⟨x, ?_, s⟩
    have a' : d.p.ram 0x709 = 0x28 ∧ d.p.ram 0x70A = 0x28 := by rw [z.grav.1, z.grav.2]; exact a
    rcases z.speed with e | e
    · exact .slow a' (by rwa [e])
    · exact hit a' e
  | climb a i hi v f b1 low =>
    have on {x y : Nat} {r' : Ram} : Has (climbOn i x y) r' ↔ (r' 0xB5 = 1 ∧ x ≤ (r' 0xCE).toNat ∧ (r' 0xCE).toNat < y) ∧ r' 0x9F = 0xFC ∧ (40 * i ≤ (r' 0x433).toNat ∧ (r' 0x433).toNat < 40 * i + 40) := by
      constructor
      · intro h
        exact ⟨on_iff.1 h.left, by simpa [VS.mem] using h.right.left (0x9F, .set [0xFC]) (by simp [fcC]), frac_iff.1 (h.right.right (0x433, frac i) (by simp))⟩
      · rintro ⟨a, b, d⟩
        exact (on_iff.2 a).app (Has.app (has_cons (by simp [VS.mem, b]) has_nil) (has_cons (frac_iff.2 d) has_nil))
    by_cases y : (c.p.ram 0xCE).toNat < 0xA6
    · obtain ⟨F, hF, kf⟩ := b.over b1 y
      refine (climb_run C h hf m st e8 hp kp i hi (.inl rfl) (on.2 ⟨⟨b1, low, y⟩, v, f⟩)).mono fun d ⟨x, z, l, hl, kl⟩ => ⟨x, ?_, far_spot hF (far_same hF kf (z _ (by simp)) (z _ (by simp)))⟩
      have a' : d.p.ram 0x709 = 0x28 ∧ d.p.ram 0x70A = 0x28 := by rw [z _ (by simp), z _ (by simp)]; exact a
      simp only [lowTag, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · obtain ⟨p1, p2, p3⟩ := on.1 kl
        exact .climb a' i hi p2 p3 p1.1 p1.2.1
      · exact hit a' (hitV_iff.1 (kl (0x9F, hitV) (by simp [hitC])))
    · have top : (c.p.ram 0xCE).toNat < 0xB1 := by
        rcases u with u | u | ⟨_, u | u⟩
        · rw [b1] at u; exact absurd u (by decide)
        · rw [b1] at u; exact absurd u (by decide)
        · exact u
        · rw [v] at u; exact absurd u.2 (by decide)
      refine (climb_run C h hf m st e8 hp kp i hi (.inr rfl) (on.2 ⟨⟨b1, by omega, top⟩, v, f⟩)).mono fun d ⟨x, z, l, hl, kl⟩ => ⟨x, ?_⟩
      have a' : d.p.ram 0x709 = 0x28 ∧ d.p.ram 0x70A = 0x28 := by rw [z _ (by simp), z _ (by simp)]; exact a
      simp only [highTag, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · obtain ⟨p1, p2, p3⟩ := on.1 kl
        exact ⟨.climb a' i hi p2 p3 p1.1 (by omega), near_spot (near_iff.2 ⟨p1.1, p1.2.1⟩)⟩
      · exact ⟨hit a' (hitV_iff.1 (kl.right (0x9F, hitV) (by simp [hitC]))), near_spot kl.left⟩
      · have v0 : d.p.ram 0x9F = 0 := by simpa [VS.mem] using kl (0x9F, .set [0]) (by simp [landed])
        refine ⟨hit a' (.inl v0), land_spot (has_cons (kl (0xB5, .set [1]) (by simp [landed])) (has_cons (kl (0xCE, bytes (0xA0 ≤ ·)) (by simp [landed])) (has_cons (mem_bytes.2 (by simp [v0])) has_nil)))⟩

#print axioms cross
end Smb.Level.Surface.Lanes

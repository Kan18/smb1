import Smb.Level.Surface.SoleSides
import Smb.Level.Surface.FairPlace

/-!
# Down on the floor: what the collision does there

`sole_run`: from `$B15A` to `$B15D` with floor in row 11 under him (`Soled`), no coin at his head (`Bare`), `$0E` = 8 and his feet up to 4 pixels in the floor while he does not rise
(`Sunk`): he has landed on it (`Settled`), or he holds the pole. The run is a trip of its own (`soleWay`), and `Trip.into` makes it one of any list of stations that has these
three, in this order, among others that may be left out: nothing here depends on the list of the collision. `SoleTrip` does it for `collides`.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Solid floor in row 11: all along the block buffer; or all but the columns 184 to 191, or 191 only, and his feet are not there. -/
structure Soled (r : Ram) : Prop where
  most : ∀ a ∈ soles24, r a = 0x54
  rest : (∀ a ∈ soles, r a = 0x54) ∨ r 0x6D &&& 1 = 0 ∨ r 0x86 < 0x74 ∨ ((∀ a ∈ soles31, r a = 0x54) ∧ r 0x86 < 0xC0)

theorem Soled.of_all {r : Ram} (h : ∀ a ∈ soles, r a = 0x54) : Soled r := ⟨fun a ha => h a (List.mem_filter.1 ha).1, .inl h⟩

/-- No coin in rows 9 and 10. -/
def Bare (r : Ram) : Prop := ∀ a ∈ brows, r a ≠ 0xC2 ∧ r a ≠ 0xC3

/-- In the floor, by 4 pixels at most, and not on his way up. -/
structure Sunk (r : Ram) : Prop where
  engine : r 0x0E = 8
  one : r 0xB5 = 1
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  low : 0xB0 ≤ r 0xCE
  high : r 0xCE < 0xB5
  down : r 0x9F < 0x80

/-- He stands on the floor; a wall may have pushed him. -/
structure Settled (r r' : Ram) : Prop where
  stands : r' 0x1D = 0
  height : r' 0xCE = 0xB0
  speed : r' 0x9F = 0
  frac : r' 0x433 = 0
  same : ∀ i ∈ ([0xB5, 0x416, 0x709, 0x70A] : List UInt16) ++ clock, r' i = r i
  aside : Aside r r'

theorem Settled.lower {r r' : Ram} (h : Settled r r') (s : Sunk r) : Lower r r' :=
  ⟨h.same _ (by decide), h.same _ (by decide), by rw [h.height]; exact s.low⟩

theorem spot_cells {r : Ram} {l : List UInt16} {p : Cells} (h : ∀ a ∈ l, r a = 0x54) (k : Has p r) : Has (Spot.cells ⟨l, p⟩) r := by
  refine Has.app (fun d hd => ?_) k
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  simpa [VS.mem] using h a ha

theorem spot_of {r : Ram} (m : late.Mem r) (h : Soled r) : ∃ k, Has (spot k).cells r := by
  have two {p q : UInt8 → Bool} (hp : p (r 0x6D) = true) (hq : q (r 0x86) = true) : Has [(0x6D, areaV p 0x6D), (0x86, areaV q 0x86)] r := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact mem_bytes.2 (by rw [hp, Bool.and_true]; exact m.glob _)
    · exact mem_bytes.2 (by rw [hq, Bool.and_true]; exact m.glob _)
  rcases h.rest with a | e | l | ⟨a, l⟩
  · exact ⟨0, spot_cells a fun d hd => absurd hd List.not_mem_nil⟩
  · have even : (r 0x6D &&& 1 == 0) = true := by simpa using e
    by_cases h1 : r 0x86 < 0x80
    · exact ⟨2, spot_cells h.most (two even (by simpa using h1))⟩
    by_cases h2 : r 0x86 < 0xF4
    · exact ⟨3, spot_cells h.most (two even (by simpa using ⟨UInt8.not_lt.1 h1, h2⟩))⟩
    by_cases h3 : r 0x86 < 0xFD
    · exact ⟨4, spot_cells h.most (two even (by simpa using ⟨UInt8.not_lt.1 h2, h3⟩))⟩
    · exact ⟨5, spot_cells h.most (two even (by simpa using h3))⟩
  · by_cases e : r 0x6D &&& 1 = 0
    · have e' : (r 0x6D &&& 1 == 0) = true := by simpa using e
      exact ⟨2, spot_cells h.most (two e' (by have : r 0x86 < 0x80 := UInt8.lt_trans l (by decide); simpa using this))⟩
    · exact ⟨1, spot_cells h.most (two (by generalize r 0x6D = u at *; simp only [beq_iff_eq]; bv_decide) (by simpa using l))⟩
  · by_cases e : r 0x6D &&& 1 = 0
    · have e' : (r 0x6D &&& 1 == 0) = true := by simpa using e
      by_cases h1 : r 0x86 < 0x80
      · exact ⟨2, spot_cells h.most (two e' (by simpa using h1))⟩
      · exact ⟨3, spot_cells h.most (two e' (by simpa using ⟨UInt8.not_lt.1 h1, UInt8.lt_trans l (by decide)⟩))⟩
    · exact ⟨6, spot_cells a (two (by generalize r 0x6D = u at *; simp only [beq_iff_eq]; bv_decide) (by simpa using l))⟩

theorem near_has {r : Ram} {k : Fin 7} (m : late.Mem r) (f : Has (spot k).cells r) (b : Bare r) (s : Sunk r) (h : Has (homeC ++ bodyC) r) : Has (nearC k) r := by
  intro d hd
  simp only [nearC, List.append_assoc, List.cons_append] at hd
  rcases List.mem_append.1 hd with hd | hd
  · exact f d hd
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    refine mem_bytes.2 ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨m.glob a, (b a ha).1, (b a ha).2⟩
  simp only [stateC, sunkC, List.cons_append, List.nil_append, List.mem_cons] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | hd
  · simpa [VS.mem] using s.engine
  · simpa [VS.mem] using s.one
  · simpa [VS.mem] using s.state
  · have := s.low; have := s.high
    simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    generalize r 0xCE = y at *; bv_decide
  · exact mem_bytes.2 (by simpa using s.down)
  · exact h d hd

theorem sole_eight : ∀ k, ((sorted (soleReq k)).any fun d => d.1 == 0x0E && d.2.sub (.set [8])) = true := by native_decide
theorem near_plain : ∀ k, plain (nearC k ++ retC) = true := by native_decide

/-! ## The run as a trip -/

/-- What `Trip` goes through: whether it may be left out, what it does, what is followed behind it. -/
abbrev Stop := Play.Kind × (Ram → Ram → Prop) × Follow

/-- `fs` has the stations of `es` in their order, each with an effect that may say less, and others that may be left out. -/
inductive Into : List Stop → List Stop → Prop
  | nil : Into [] []
  | skip {R : Ram → Ram → Prop} {m : Follow} {es fs : List Stop} : Into es fs → Into es ((.opt, R, m) :: fs)
  | keep {k : Play.Kind} {R R' : Ram → Ram → Prop} {m : Follow} {es fs : List Stop} : (∀ a b, R a b → R' a b) → Into es fs → Into ((k, R, m) :: es) ((k, R', m) :: fs)

theorem Trip.into {g e : Bool} {es fs : List Stop} (h : Into es fs) : ∀ {m : Follow} {r r' : Ram}, Trip g e m es r r' → Trip g e m fs r r' := by
  induction h with
  | nil => exact id
  | skip _ ih => exact fun t => .inl ⟨rfl, ih t⟩
  | keep w _ ih =>
    rintro m r r' (⟨o, t⟩ | t | ⟨a, b, s, f, t⟩)
    · exact .inl ⟨o, ih t⟩
    · exact .inr (.inl t)
    · exact .inr (.inr ⟨a, b, s, w a b f, ih t⟩)

/-- The landing, from `$DCF6` or later to `$DD5E`. -/
structure Lands (x y : Ram) : Prop where
  engine : x 0x0E = 8
  engine' : y 0x0E = 8
  low : 0xB0 ≤ x 0xCE
  high : x 0xCE < 0xB5
  stands : y 0x1D = 0
  height : y 0xCE = 0xB0
  speed : y 0x9F = 0
  frac : y 0x433 = 0
  same : ∀ a, a < 0x800 → inRanges landW a = false → y a = x a

/-- A landing, a wall, the pole. -/
def soleWay : List Stop := [(.opt, Lands, flying), (.opt, Push.Pushed, flying), (.opt, Did poleFam, gripping)]

theorem sole_low : ∀ k, ((sorted (soleReq k)).any fun d => d.1 == 0xCE && d.2.sub (.set [0xB0, 0xB1, 0xB2, 0xB3, 0xB4])) = true := by native_decide

theorem lands_of {k : Fin 7} {x y : Ram} (d : Did (soleFam k) x y) : Lands x y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have known {a : UInt16} {v : VS} (h : ((sorted (soleReq k)).any fun d => d.1 == a && d.2.sub v) = true) : v.mem (x a) = true := by
    obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact VS.sub_sound e.2 (e.1 ▸ pre d hd)
  have y0 : 0xB0 ≤ x 0xCE ∧ x 0xCE < 0xB5 := by
    have := known (sole_low k)
    simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this
    rcases this with e | e | e | e | e <;> rw [e] <;> decide
  exact {
    engine := by simpa [VS.mem] using known (sole_eight k)
    engine' := by simpa [VS.mem] using post (0x0E, .set [8]) (by simp [floorC])
    low := y0.1, high := y0.2
    stands := by simpa [VS.mem] using post (0x1D, .set [0]) (by simp [floorC])
    height := by simpa [VS.mem] using post (0xCE, .set [0xB0]) (by simp [floorC])
    speed := by simpa [VS.mem] using post (0x9F, .set [0]) (by simp [floorC])
    frac := by simpa [VS.mem] using post (0x433, .set [0]) (by simp [floorC])
    same := same }

theorem floor_flies {r r' : Ram} (s : floorW.Still r r') : flying.Still r r' :=
  ⟨fun a ha => s.1 a (List.mem_cons_of_mem _ ha), fun d hd => by
    obtain rfl := List.mem_singleton.1 hd
    exact .inl (s.1 0x1D List.mem_cons_self)⟩

/-- His feet, then his sides. -/
theorem sole_way {r x y y' e : Ram} (a : flying.Still r x) (d : Lands x y) (b : floorW.Still y y') (t : Trip false true floorW (effs2 sides) y' e) :
    Trip false true flying soleWay r e := by
  refine .inr (.inr ⟨x, y, a, d, ?_⟩)
  replace t := Trip.after b t
  have pole {z : Ram} (t : Trip false true floorW (effs2 [(.opt, poleJ, gripping)]) z e) : Trip false true flying [(.opt, Did poleFam, gripping)] z e := by
    rcases Trip.opt t with t | ⟨u, v, s, f, t⟩
    · exact .inl ⟨rfl, rfl, floor_flies t.2⟩
    · exact .inr (.inr ⟨u, v, floor_flies s, f, t⟩)
  rcases Trip.opt t with t | ⟨u, v, s, f, t⟩
  · exact .inl ⟨rfl, pole t⟩
  · exact .inr (.inr ⟨u, v, floor_flies s, f, pole t⟩)

/-- What the landing and the sides do, put together. -/
theorem settles {r x y y' e : Ram} (a : flying.Still r x) (d : Lands x y) (b0 : floorW.Still y y')
    (t : Trip false true floorW (effs2 sides) y' e) : Settled r e ∨ e 0x0E = 4 := by
  have w := clear_of (l := ([0xB5, 0x416, 0x709, 0x70A] : List UInt16) ++ calm ++ going) d.same (by native_decide)
  have a1 : ∀ i ∈ ([0xB5, 0x416, 0x709, 0x70A] : List UInt16) ++ clock ++ going, x i = r i := still_cells a (by native_decide)
  have y1 : y 0x0E = x 0x0E := d.engine'.trans d.engine.symm
  have k1 : ∀ i ∈ ([0xB5, 0x416, 0x709, 0x70A] : List UInt16) ++ clock, y i = r i := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (w i (List.mem_append_left _ (List.mem_append_left _ hi))).trans (a1 i (List.mem_append_left _ (List.mem_append_left _ hi)))
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact y1.trans (a1 _ (by decide))
      · exact (w i (List.mem_append_left _ (List.mem_append_right _ hi))).trans (a1 i (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))))
  have g1 : Still r y := fun i hi => (w i (List.mem_append_right _ hi)).trans (a1 i (List.mem_append_right _ hi))
  have p1 : y 0x1D = 0 ∧ y 0xCE = 0xB0 ∧ y 0x9F = 0 ∧ y 0x433 = 0 := ⟨d.stands, d.height, d.speed, d.frac⟩
  -- the cells his sides leave alone, and the pole
  let l : List UInt16 := vert ++ 0x1D :: clock
  have done {z : Ram} (k : ∀ i ∈ l, z i = y i) (g : Aside y z) : Settled r z := by
    refine ⟨(k _ (by decide)).trans p1.1, (k _ (by decide)).trans p1.2.1, (k _ (by decide)).trans p1.2.2.1, (k _ (by decide)).trans p1.2.2.2, fun i hi =>
      (k i (by revert i; decide)).trans (k1 i hi), ?_⟩
    rcases g with g | ⟨u, v, g, p, g'⟩
    · exact .inl (g1.trans g)
    · exact .inr ⟨u, v, g1.trans g, p, g'⟩
  have still {u v : Ram} (s : floorW.Still u v) : (∀ i ∈ l, v i = u i) ∧ Still u v := ⟨still_cells s (by native_decide), still_cells s (by native_decide)⟩
  have pole {z : Ram} (t : Trip false true floorW (effs2 [(.opt, poleJ, gripping)]) z e) : ((∀ i ∈ l, e i = z i) ∧ Still z e) ∨ e 0x0E = 4 := by
    rcases Trip.opt t with t | ⟨u, v, s, f, t⟩
    · exact .inl (still t.2)
    · right
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam u v := f
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      rw [t.2.1 0x0E List.mem_cons_self]
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
  have b := still b0
  rcases Trip.opt t with t | ⟨u, v, s, f, t⟩
  · exact (pole t).imp_left fun p => done (fun i hi => (p.1 i hi).trans (b.1 i hi)) (.inl (b.2.trans p.2))
  · have f : Push.Pushed u v := f
    have p := still (b0.trans s)
    have q : ∀ i ∈ l, v i = u i := fun i hi => f.1 i (by revert i; decide)
    exact (pole t).imp_left fun k => done (fun i hi => ((k.1 i hi).trans (q i hi)).trans (p.1 i hi)) (.inr ⟨u, v, p.2, f, k.2⟩)

/-- **His feet in the floor, he lands, whatever is above it.** -/
theorem sole_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (b : Has (homeC ++ bodyC) c.p.ram) (f : Soled c.p.ram) (n : Bare c.p.ram) (s : Sunk c.p.ram) :
    Thru late.spec V c fun d => Here 0xB15D 0xF7 .top d ∧ Has (homeC ++ bodyC) d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧
      (Settled c.p.ram d.p.ram ∨ d.p.ram 0x0E = 4) ∧ Trip false true flying soleWay c.p.ram d.p.ram := by
  obtain ⟨k, f⟩ := spot_of h.mem f
  refine (body_goes (js := []) (call_ok k) (near_plain k) (by simp) (by simp) h (near_has h.mem f n s b)).bind fun c1 ⟨h1, b1, s1, t1⟩ => ?_
  refine (body_goes (feet_ok k) (by native_decide) (by simp [feet, soleJ, stretchJoint]) (by simp [feet]) h1 b1).bind fun c2 ⟨h2, b2, s2, t2⟩ => ?_
  refine (body_goes sides_ok (by native_decide) (fun j hj r => by
      simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) (by simp [sides]) h2 b2).mono fun d ⟨h3, b3, s3, t3⟩ =>
    ⟨h3, b3, fun a ha => ((s3 a ha).trans (s2 a ha)).trans (s1 a ha), ?_⟩
  obtain ⟨x, y, k1, k2, k3⟩ := Trip.must t2
  have a := t1.2.trans k1
  exact ⟨settles a (lands_of k2) k3.2 t3, sole_way a (lands_of k2) k3.2 t3⟩

#print axioms sole_run
end Smb.Level.Surface.Falling

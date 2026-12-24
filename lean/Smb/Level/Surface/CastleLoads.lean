import Smb.Level.Surface.CastleLoad

/-!
# The level loader while the screen moves, with the map

`Loads M x`: the loader is at state `i` of its list, from 81 on, and four times (its number and the calls left of its round) plus `$73D` is at most `M + x`; `$73D` is
below 64 + `x`. A call keeps the sum, and the scroll raises `$73D` by the pixels it goes. So with `M + x` at most 735 the loader does not come to the end of its list,
where the pole's columns would be next. `x` is his way since the pole, 88 pixels at most. `countJ` is the joint, with the cut of `mapLoadJ`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (own final tiles writes rows Known)

/-- In front of the call the round's 32 pixels are taken off. -/
def takeCases : List (Cells × Cells) := (List.range 128).map fun k =>
  (sorted (none2 ++ [(0x71F, .set [0]), (0x773, .set [0]), (0x73D, .set [(32 + k).toUInt8])]), none2 ++ [(0x71F, .set [0]), (0x73D, .set [k.toUInt8])])
theorem take_ok : last.casesOk Map.mapHints 0xAF6F 0xAF8F 0xF9 [(0x73D, 0x73D), (0x340, 0x340)] takeCases = true := by native_decide
theorem skip_ok : last.casesOk Map.mapHints 0xAF6F 0xAF92 0xF9 [] [([(0x773, .set [6])], [])] = true := by native_decide
def rounds : List Nat := states.filter fun i => taskOf i == 0 && i < final
def callFam (i : Nat) : Family := ⟨writes i, [⟨sorted (own i ++ none2), [none2 ++ own (i + 1), next6 ++ own (i + 1)]⟩]⟩
theorem call_ok : last.familiesOk Map.mapHints .top 0xAF8F 0xAF92 0xF9 (rounds.map callFam) = true := by native_decide
theorem calls_within : (rounds.all fun i => !inRanges (writes i) 0x73D && (List.range 0x800).all fun a => inRanges loadRanges a.toUInt16 || !inRanges (writes i) a.toUInt16) = true := by
  native_decide
theorem own_task : (states.all fun i => (own i).any (fun d => d.1 == 0x71F && d.2.sub (.set [taskOf i])) && (own i).all fun d => d.1 != 0x73D && d.1 != 0x340 && decide (d.1 < 0x800)) = true := by native_decide
theorem own_loader : ((List.range (final + 1)).all fun i => (own i).all fun d => loaderCells.contains d.1) = true := by native_decide
theorem mult : ((List.range (final + 1)).all fun i => decide (i < 81) || decide (735 < 4 * (i + (taskOf i).toNat)) || (decide (i + (taskOf i).toNat ≤ final) && states.contains i)) = true := by native_decide

structure LoadsAt (M x i : Nat) (r : Ram) : Prop where
  from81 : 81 ≤ i
  upTo : i ≤ final
  own : Known (own i) r
  due : (r 0x73D).toNat < 64 + x
  room : 4 * (i + (taskOf i).toNat) + (r 0x73D).toNat ≤ M + x

def Loads (M x : Nat) (r : Ram) : Prop := ∃ i, LoadsAt M x i r

variable {M x : Nat}

theorem LoadsAt.in_list {i : Nat} {r : Ram} (g : LoadsAt M x i r) (hM : M + x ≤ 735) : i + (taskOf i).toNat ≤ final ∧ i ∈ states := by
  have r1 := g.room
  have r2 := g.from81
  have := List.all_eq_true.1 mult i (List.mem_range.2 (by have := g.upTo; omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.contains_eq_mem] at this
  rcases this with (a | a) | a
  · omega
  · omega
  · exact a

/-- The scroll goes `u` pixels, and he walks as many or more. -/
theorem Loads.scrolled {y u : Nat} {r e : Ram} (h : Loads M x r) (k : ∀ a ∈ loaderCells, e a = r a) (n : (e 0x73D).toNat = (r 0x73D).toNat + u)
    (le : x + u ≤ y) (hM : M + x ≤ 735) : Loads M y e := by
  obtain ⟨i, g⟩ := h
  have t := g.in_list hM
  refine ⟨i, g.from81, g.upTo, fun d hd => ?_, by rw [n]; have := g.due; omega, by rw [n]; have := g.room; omega⟩
  have c : d.1 ∈ loaderCells := by
    have := List.all_eq_true.1 (List.all_eq_true.1 own_loader i (List.mem_range.2 (by omega))) d hd
    simpa using this
  rw [k _ c]; exact g.own d hd
theorem Loads.same {r e : Ram} (h : Loads M x r) (k : ∀ a ∈ loaderCells, e a = r a) (n : e 0x73D = r 0x73D) (hM : M + x ≤ 735) : Loads M x e :=
  h.scrolled (u := 0) k (by rw [n]; rfl) (Nat.le_refl _) hM

structure CountStep (M x : Nat) (r r' : Ram) : Prop where
  goes : Loads M x r'
  same : ∀ a, a < 0x800 → inRanges loadRanges a = false → r' a = r a

attribute [local irreducible] last own writes in
theorem count_run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (n : c.p.ram 0x340 = 0)
    (hM : M + x ≤ 735) (hx : x ≤ 88) (g : Loads M x c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xAF92 0xF9 loadRanges c.p.ram c' ∧ CountStep M x c.p.ram c'.p.ram ∧
      (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, g⟩ := g
  obtain ⟨top, inS⟩ := g.in_list hM
  have z : Known none2 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have r1 := g.room
  have r2 := g.due
  have r3 := g.from81
  have tk := List.all_eq_true.1 tasks_go i inS
  have left {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known p r := fun d hd => k d (List.mem_append_left _ hd)
  have right {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known q r := fun d hd => k d (List.mem_append_right _ hd)
  have pre0 : Known (sorted (Map.own i ++ none2)) c.p.ram := fun d hd => (List.mem_append.1 (mem_sorted hd)).elim (g.own d) (z d)
  have ot := List.all_eq_true.1 own_task i inS
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ot
  have t71F : c.p.ram 0x71F = taskOf i := by
    obtain ⟨⟨d, hd, e1, e2⟩, -⟩ := ot
    have := g.own d hd
    rw [e1] at this; simpa [VS.mem] using VS.sub_sound e2 this
  have six : c.p.ram 0x773 = 0 ∨ c.p.ram 0x773 = 6 := by
    have ok : (gAt last.G 0x773).sub (.set [0, 6]) = true := by native_decide
    simpa [VS.mem] using VS.sub_sound ok (m.glob 0x773)
  have wide {F : Family} (hF : F ∈ loadFams) : ∀ a, a < 0x800 → inRanges loadRanges a = false → inRanges F.writes a = false := fun b hb hw => by
    have := List.all_eq_true.1 (List.all_eq_true.1 loads_within F hF) b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
    rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
    simpa using this
  by_cases t : taskOf i = 0
  rotate_left
  · -- in the middle of a round
    have hF : (⟨writes i, [⟨sorted (Map.own i ++ none2), [none2 ++ Map.own (i + 1), next6 ++ Map.own (i + 1), none2 ++ Map.own i]⟩]⟩ : Family) ∈ loadFams := by
      refine List.mem_flatMap.2 ⟨i, inS, ?_⟩
      unfold loadFams1; rw [ite_eq_left t]; exact List.mem_singleton.2 rfl
    have tpos : 0 < (taskOf i).toNat := by
      rcases Nat.eq_zero_or_pos (taskOf i).toNat with h | h
      · exact absurd (UInt8.toNat_inj.1 h) t
      · exact h
    have off : inRanges (writes i) 0x73D = false := by
      have : ∀ i ∈ states, inRanges (writes i) 0x73D = false := by native_decide
      exact this i inS
    rw [ite_eq_left t] at tk
    have tk' : (taskOf (i + 1)).toNat + 1 = (taskOf i).toNat := by
      simp only [Bool.or_eq_true, beq_iff_eq] at tk
      exact tk.resolve_left (by omega)
    refine (Area.did loads_ok hF (List.mem_singleton.2 rfl) h fl rfl pre0 m).mono fun c' ⟨a, _, l, hl, k⟩ => ?_
    have a' := across_wider a (w' := loadRanges) (wide hF)
    have s : c'.p.ram 0x73D = c.p.ram 0x73D := a.same 0x73D (by decide) off
    have next (o : Known (Map.own (i + 1)) c'.p.ram) : Loads M x c'.p.ram := ⟨i + 1, by omega, by omega, o, by rw [s]; exact r2, by rw [s]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨a', ⟨next (right k), a'.same⟩, .inl (left k)⟩
    · exact ⟨a', ⟨next (right k), a'.same⟩, .inr (left k)⟩
    · exact ⟨a', ⟨⟨i, r3, g.upTo, right k, by rw [s]; exact r2, by rw [s]; exact r1⟩, a'.same⟩, .inl (left k)⟩
  have stay {c' : Plan.Core} (a : last.Across 0xAF92 0xF9 [] c.p.ram c') : last.Across 0xAF92 0xF9 loadRanges c.p.ram c' ∧ CountStep M x c.p.ram c'.p.ram ∧
      (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    have a' := across_wider a (w' := loadRanges) fun _ _ _ => rfl
    have e {b : UInt16} (hb : b < 0x800) : c'.p.ram b = c.p.ram b := a.same b hb rfl
    refine ⟨a', ⟨⟨i, r3, g.upTo, fun d hd => ?_, by rw [e (by decide)]; exact r2, by rw [e (by decide)]; exact r1⟩, a'.same⟩, .inl fun d hd => ?_⟩
    · rw [e (ot.2 d hd).2]; exact g.own d hd
    · rw [List.mem_singleton.1 hd]; dsimp only; rw [e (by decide)]; simp [VS.mem, n]
  rcases six with s0 | s6
  rotate_left
  · exact (Area.cases skip_ok (List.mem_singleton.2 rfl) h fl (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, s6]) m).mono fun c' ⟨a, _⟩ => stay a
  by_cases d : 0x20 ≤ (c.p.ram 0x73D).toNat
  rotate_left
  · -- between two rounds, and none is due
    have hF : (⟨[], [⟨sorted (Map.own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ Map.own i ++ [(0x73D, low32)]]⟩]⟩ : Family) ∈ loadFams := by
      refine List.mem_flatMap.2 ⟨i, inS, ?_⟩
      unfold loadFams1; rw [ite_eq_right (not_not_intro t)]; exact List.mem_cons_self
    refine (Area.did loads_ok hF (List.mem_singleton.2 rfl) h fl rfl (fun d' hd => ?_) m).mono fun c' ⟨a, _, _⟩ => stay a
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact (List.mem_append.1 hd).elim (g.own d') (z d')
    · rw [List.mem_singleton.1 hd]; exact mem_low32.2 (by show (c.p.ram 0x73D).toNat < 0x20; omega)
  -- a round begins
  have lt : i < final := by rw [t] at r1; simp only [final, UInt8.toNat_zero] at *; omega
  have hr : i ∈ rounds := List.mem_filter.2 ⟨inS, by simp [t, lt]⟩
  rw [ite_eq_right (not_not_intro t)] at tk
  have tk' : (taskOf (i + 1)).toNat = 7 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at tk
    exact tk.resolve_left (by omega)
  have cw := List.all_eq_true.1 calls_within i hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at cw
  refine (Area.cases take_ok (List.mem_map.2 ⟨(c.p.ram 0x73D).toNat - 32, List.mem_range.2 (by omega), rfl⟩) h fl (fun d' hd => ?_) m).bind fun c1 ⟨q1, k1⟩ => ?_
  · have hd := mem_sorted hd
    simp only [none2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [VS.mem, n]
    · simp [VS.mem, t71F, t]
    · simp [VS.mem, s0]
    · show (VS.set [(32 + ((c.p.ram 0x73D).toNat - 32)).toUInt8]).mem (c.p.ram 0x73D) = true
      rw [show 32 + ((c.p.ram 0x73D).toNat - 32) = (c.p.ram 0x73D).toNat by omega]
      simp [VS.mem]
  have n1 : (c1.p.ram 0x73D).toNat = (c.p.ram 0x73D).toNat - 32 := by
    have : c1.p.ram 0x73D = ((c.p.ram 0x73D).toNat - 32).toUInt8 := by simpa [VS.mem] using k1 (0x73D, .set [((c.p.ram 0x73D).toNat - 32).toUInt8]) (by simp)
    rw [this]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  have own1 : Known (Map.own i) c1.p.ram := fun d' hd => by
    obtain ⟨⟨o1, o2⟩, o3⟩ := ot.2 d' hd
    rw [q1.same _ o3 (by simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; constructor <;> bv_decide)]
    exact g.own d' hd
  refine (Area.did call_ok (List.mem_map.2 ⟨i, hr, rfl⟩) (List.mem_singleton.2 rfl) q1.here q1.flags rfl (fun d' hd => ?_) q1.mem).mono fun c' ⟨a, _, l, hl, k⟩ => ?_
  · exact (List.mem_append.1 (mem_sorted hd)).elim (own1 d') fun hd => k1 d' (List.mem_append_left _ hd)
  have s : (c'.p.ram 0x73D).toNat = (c.p.ram 0x73D).toNat - 32 := by rw [a.same 0x73D (by decide) cw.1, n1]
  have a' : last.Across 0xAF92 0xF9 loadRanges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun b hb hw => by
    have w1 : inRanges (writes i) b = false := by
      have := List.all_eq_true.1 cw.2 b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
      rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
      simpa using this
    have w2 : inRanges [(0x73D, 0x73D), (0x340, 0x340)] b = false := by
      have e1 : b ≠ 0x73D := fun e => by rw [e] at hw; revert hw; decide
      have e2 : b ≠ 0x340 := fun e => by rw [e] at hw; revert hw; decide
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> bv_decide
    exact (a.same b hb w1).trans (q1.same b hb w2)⟩
  have next (o : Known (Map.own (i + 1)) c'.p.ram) : Loads M x c'.p.ram := by
    rw [t] at r1
    exact ⟨i + 1, by omega, by omega, o, by rw [s]; omega, by rw [s, tk']; simp only [UInt8.toNat_zero] at r1; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨a', ⟨next (right k), a'.same⟩, .inl (left k)⟩
  · exact ⟨a', ⟨next (right k), a'.same⟩, .inr (left k)⟩

/-- **The loader and the count, at his pixel.** From the pole to pixel `$C6B` the way is 0. -/
def Counting (r : Ram) : Prop := (r 0x86).toNat ≤ 0xC3 ∧ Loads 647 ((r 0x86).toNat - 0x6B) r

structure MapStep (r r' : Ram) : Prop where
  goes : Counting r'
  same : ∀ a, a < 0x800 → inRanges loadRanges a = false → r' a = r a

attribute [local irreducible] last in
/-- **The loader's cut, with the count.** -/
def countJ : Joint last where
  cut := loadCutM
  eff := MapStep
  need := Counting
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [loadCutM, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    obtain ⟨g1, g2⟩ := g
    refine (count_run at_ fl f.mem z (by omega) (by omega) g2).mono ?_
    rintro c' ⟨a, e, k⟩
    have p : c'.p.ram 0x86 = c.p.ram 0x86 := a.same _ (by decide) (by native_decide)
    refine ⟨?_, ⟨⟨by rw [p]; exact g1, by rw [p]; exact e.goes⟩, e.same⟩, fun i hi => ?_⟩
    · rcases k with k | k
      · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩
    · have := List.all_eq_true.1 loads_spare i (List.mem_append_right _ hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact a.same i this.1 this.2

/-- What does not touch the loader's cells, `$73D` and his pixel keeps it. -/
theorem Counting.keep {r e : Ram} (h : Counting r) (k : ∀ a ∈ loaderCells, e a = r a) (n : e 0x73D = r 0x73D) (p : e 0x86 = r 0x86) : Counting e :=
  ⟨by rw [p]; exact h.1, by rw [p]; exact h.2.same k n (by have := h.1; omega)⟩

#print axioms countJ
end Smb.Level.Surface.Home

import Smb.Level.Surface.StrollStairs
import Smb.Level.Surface.StrollShove
import Smb.Level.Play.Lead

/-!
# The loader while he is in the stairs

`Loads 479 0`: the loader has yet to make its call 120, so it draws no column beyond 213. The columns 214 to 223 lie on the cells of the stairs (`stairsMap`). The scroll is locked, so
it stays so. `near_run` is `count_run` with fewer cells; `nearJ` is the joint. `loads_of_lead`: that is how it is if the loader is at most 384 pixels ahead of the screen (`Lead`), and
the screen's left edge is at `$B6A` or further left.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known own writes final rows)
open Smb.Bound.SpeedLink (HC hc)

variable {r : Ram}

/-- What the loader may write now: its own cells, and the columns 205 to 213. -/
def nearRanges : List (UInt16 × UInt16) :=
  [(0, 8), (0x10D, 0x10D), (0x1ED, 0x1F9), (0x340, 0x37F), (0x3F9, 0x3FF), (0x6A0, 0x6AD), (0x71F, 0x721), (0x725, 0x726), (0x728, 0x732),
    (0x734, 0x735), (0x73D, 0x73D), (0x773, 0x773)] ++
  (List.range 9).flatMap fun k => (List.range 13).map fun r => (Map.place (205 + k) r, Map.place (205 + k) r)

theorem near_within : ((List.range 119).all fun i => (List.range 0x800).all fun a => inRanges nearRanges a.toUInt16 || decide (i < 81) || !inRanges (writes i) a.toUInt16) = true := by native_decide
theorem near_stairs : (stairsAt.all fun a => decide (a < 0x800) && !inRanges nearRanges a) = true := by native_decide
theorem near_load : ((List.range 0x800).all fun a => inRanges loadRanges a.toUInt16 || !inRanges nearRanges a.toUInt16) = true := by native_decide
theorem load_near {a : UInt16} (l : a < 0x800) (n : inRanges loadRanges a = false) : inRanges nearRanges a = false := by
  have := List.all_eq_true.1 near_load a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 l))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, n] at this
  simpa using this

structure NearStep (r r' : Ram) : Prop where
  goes : Loads 479 0 r'
  same : ∀ a, a < 0x800 → inRanges nearRanges a = false → r' a = r a

attribute [local irreducible] last own writes in
theorem near_run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (n : c.p.ram 0x340 = 0)
    (g : Loads 479 0 c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xAF92 0xF9 nearRanges c.p.ram c' ∧ NearStep c.p.ram c'.p.ram ∧
      (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, g⟩ := g
  obtain ⟨top, inS⟩ := g.in_list (by omega)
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
  have wide (hi : i ≤ 118) : ∀ a, a < 0x800 → inRanges nearRanges a = false → inRanges (writes i) a = false := fun b hb hw => by
    have := List.all_eq_true.1 (List.all_eq_true.1 near_within i (List.mem_range.2 (by omega))) b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
    rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
    simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact this.resolve_left (by omega)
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
    have a' := across_wider a (w' := nearRanges) (wide (by omega))
    have s : c'.p.ram 0x73D = c.p.ram 0x73D := a.same 0x73D (by decide) off
    have next (o : Known (Map.own (i + 1)) c'.p.ram) : Loads 479 0 c'.p.ram := ⟨i + 1, by omega, by omega, o, by rw [s]; exact r2, by rw [s]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨a', ⟨next (right k), a'.same⟩, .inl (left k)⟩
    · exact ⟨a', ⟨next (right k), a'.same⟩, .inr (left k)⟩
    · exact ⟨a', ⟨⟨i, r3, g.upTo, right k, by rw [s]; exact r2, by rw [s]; exact r1⟩, a'.same⟩, .inl (left k)⟩
  have stay {c' : Plan.Core} (a : last.Across 0xAF92 0xF9 [] c.p.ram c') : last.Across 0xAF92 0xF9 nearRanges c.p.ram c' ∧ NearStep c.p.ram c'.p.ram ∧
      (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    have a' := across_wider a (w' := nearRanges) fun _ _ _ => rfl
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
  have a' : last.Across 0xAF92 0xF9 nearRanges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun b hb hw => by
    have w1 : inRanges (writes i) b = false := wide (by rw [t] at r1; simp only [UInt8.toNat_zero] at r1; omega) b hb hw
    have w2 : inRanges [(0x73D, 0x73D), (0x340, 0x340)] b = false := by
      have e1 : b ≠ 0x73D := fun e => by rw [e] at hw; revert hw; decide
      have e2 : b ≠ 0x340 := fun e => by rw [e] at hw; revert hw; decide
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> bv_decide
    exact (a.same b hb w1).trans (q1.same b hb w2)⟩
  have next (o : Known (Map.own (i + 1)) c'.p.ram) : Loads 479 0 c'.p.ram := by
    rw [t] at r1
    exact ⟨i + 1, by omega, by omega, o, by rw [s]; omega, by rw [s, tk']; simp only [UInt8.toNat_zero] at r1; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨a', ⟨next (right k), a'.same⟩, .inl (left k)⟩
  · exact ⟨a', ⟨next (right k), a'.same⟩, .inr (left k)⟩

section
attribute [local irreducible] last
/-- **The loader's cut**, while it is short of the stairs' cells. -/
def nearJ : Joint last where
  cut := loadCutM
  eff := NearStep
  need := Loads 479 0
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [loadCutM, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    refine (near_run at_ fl f.mem z g).mono ?_
    rintro c' ⟨a, e, k⟩
    have a' : last.Across 0xAF92 0xF9 loadRanges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun i l n => a.same i l (load_near l n)⟩
    refine ⟨?_, e, fun i hi => ?_⟩
    · rcases k with k | k
      · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a' k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a' k⟩
    · have := List.all_eq_true.1 loads_spare i (List.mem_append_right _ hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact a'.same i this.1 this.2
end

/-! ## From the lead over the screen -/

theorem own_ahead : ((List.range (final + 1)).all fun i => decide (i < 81) || ([(0x71F, 1), (0x725, 2), (0x726, 3)] : List (UInt16 × Nat)).all fun p =>
    (own i).any fun d => d.1 == p.1 && d.2.sub (.set [(rows.getD i []).getD p.2 0])) = true := by native_decide
/-- The loader's place and its call go together. -/
theorem call_ahead : ((List.range (final + 1)).all fun i => decide (i < 81) || (
    let t := ((rows.getD i []).getD 1 0).toNat
    decide (4 * (i + (taskOf i).toNat) + 2944 ≤ 16 * (16 * ((rows.getD i []).getD 2 0).toNat + ((rows.getD i []).getD 3 0).toNat + if t = 0 then 0 else if t ≤ 4 then 1 else 2)))) = true := by
  native_decide

theorem loads_of_lead {M : Nat} (h : Loads M 0 r) (lead : Lead 384 r) (left : (hc r).L ≤ 0xB6A) : Loads 479 0 r := by
  obtain ⟨i, g⟩ := h
  have m := List.mem_range.2 (Nat.lt_succ_of_le g.upTo)
  have a := List.all_eq_true.1 own_ahead i m
  have b := List.all_eq_true.1 call_ahead i m
  have f := g.from81
  have n : decide (i < 81) = false := by simp; omega
  simp only [n, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at a b
  have val {x : UInt16} {v : UInt8} (h : ((own i).any fun d => d.1 == x && d.2.sub (.set [v])) = true) : r x = v := by
    obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    have := g.own d hd
    rw [e.1] at this; simpa [VS.mem] using VS.sub_sound e.2 this
  have t := val a.1; have p := val a.2.1; have q := val a.2.2
  have l := UInt16.le_iff_toNat_le.1 left
  rw [show (0xB6A : UInt16).toNat = 2922 from rfl] at l
  unfold Lead at lead
  rw [screen_left] at lead
  unfold ahead at lead
  rw [rest_eq, t] at lead
  unfold column at lead
  rw [p, q] at lead
  exact ⟨i, g.from81, g.upTo, g.own, g.due, by omega⟩

#print axioms nearJ
#print axioms loads_of_lead
end Smb.Level.Surface.Home

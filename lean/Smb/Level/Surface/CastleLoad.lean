import Smb.Level.Surface.MapSteps
import Smb.Level.Surface.CastleGrip

/-!
# The level loader while the scroll is locked, with the map

`mapLoadJ`: the cut `$AF6F` to `$AF92` of a frame. From column 204 on (state 81 of the list in `MapData`) the loader draws only columns that nobody sees, and
leaves the pole, the ground around it and the way to the castle (`walls`) alone, and the slots of the enemies too. Without scrolling it stops: the number
of its state, the calls left in its round (`$71F`) and 8 for a round that is due (`$73D` at 32 or more) add up to the same as before (`LoadAt`), so it does not come
round to the pole's columns again.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (own final tiles writes rows Known)

/-- The pole's columns, 196 to 200 in rows 8 to 12, and the columns 201 to 204 in rows 8 to 10. -/
def walls : Cells := tiles 81
/-- The cells of the loader. -/
def loaderCells : List UInt16 := Map.fixed.map (·.1) ++ Map.moving

/-- The calls left of a round. -/
def taskOf (i : Nat) : UInt8 := (rows.getD i []).getD 1 0

def low32 : VS := .set ((List.range 0x20).map Nat.toUInt8)
def high32 : VS := .set ((List.range 0x20).map fun n => (0x20 + n).toUInt8)
/-- The families for state `i`: in the middle of a round the loader is called, or `$773` is 6 and it is not; between two rounds it is called only
if 32 pixels are due. -/
def loadFams1 (i : Nat) : List Family :=
  if taskOf i ≠ 0 then [⟨writes i, [⟨sorted (own i ++ none2), [none2 ++ own (i + 1), next6 ++ own (i + 1), none2 ++ own i]⟩]⟩]
  else ⟨[], [⟨sorted (own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ own i ++ [(0x73D, low32)]]⟩]⟩ ::
    if i < final then [⟨(0x73D, 0x73D) :: writes i, [⟨sorted (own i ++ none2 ++ [(0x73D, high32)]),
      [none2 ++ own (i + 1) ++ [(0x73D, low32)], next6 ++ own (i + 1) ++ [(0x73D, low32)], none2 ++ own i ++ [(0x73D, high32)]]⟩]⟩] else []
def states : List Nat := (List.range (final - 80)).map (81 + ·)
def loadFams : List Family := states.flatMap loadFams1

def loadStretch (fam : List Family) : Bool := last.familiesOk Map.mapHints .top 0xAF6F 0xAF92 0xF9 fam

theorem loads_ok : loadStretch loadFams = true := by native_decide

/-! ## As a cut -/

/-- What the loader may write from state 81 on: its own cells, and the columns 205 to 227. -/
def loadRanges : List (UInt16 × UInt16) :=
  [(0, 8), (0x10D, 0x10D), (0x1ED, 0x1F9), (0x340, 0x37F), (0x3F9, 0x3FF), (0x6A0, 0x6AD), (0x71F, 0x721), (0x725, 0x726), (0x728, 0x732),
    (0x734, 0x735), (0x73D, 0x73D), (0x773, 0x773)] ++
  (List.range 23).flatMap fun k => (List.range 13).map fun r => (Map.place (205 + k) r, Map.place (205 + k) r)

theorem loads_within : (loadFams.all fun F => (List.range 0x800).all fun a => inRanges loadRanges a.toUInt16 || !inRanges F.writes a.toUInt16) = true := by
  native_decide
/-- The walls, his cells, the enemies' slots and the clocks are left alone. -/
theorem loads_spare : ((walls.map (·.1) ++ saved).all fun a => decide (a < 0x800) && !inRanges loadRanges a) = true := by native_decide

/-- Column 205 or a later one is next, and the columns that are due end before column 228. -/
structure LoadAt (i : Nat) (r : Ram) : Prop where
  from81 : 81 ≤ i
  own : Known (own i) r
  due : (r 0x73D).toNat < 0x40
  room : i + (taskOf i).toNat + (if 0x20 ≤ (r 0x73D).toNat then 8 else 0) ≤ final

def Loading (r : Ram) : Prop := ∃ i, LoadAt i r

theorem tasks_go : (states.all fun i => i == final || (if taskOf i ≠ 0 then (taskOf (i + 1)).toNat + 1 == (taskOf i).toNat else (taskOf (i + 1)).toNat == 7)) = true := by
  native_decide

def loadCutM : Cut where
  pc := 0xAF6F
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b && (known last.G b 0x340).sub (.set [0])
  after b := [pastBox b 0xAF92 loadRanges none2, pastBox b 0xAF92 loadRanges next6]

structure LoadStep (r r' : Ram) : Prop where
  goes : Loading r'
  same : ∀ a, a < 0x800 → inRanges loadRanges a = false → r' a = r a

theorem mem_low32 {v : UInt8} : low32.mem v = true ↔ v.toNat < 0x20 := by
  have : ∀ v ∈ allBytes, low32.mem v = decide (v.toNat < 0x20) := by native_decide
  rw [this v (Play.mem_allBytes _), decide_eq_true_eq]
theorem mem_high32 {v : UInt8} : high32.mem v = true ↔ 0x20 ≤ v.toNat ∧ v.toNat < 0x40 := by
  have : ∀ v ∈ allBytes, high32.mem v = decide (0x20 ≤ v.toNat ∧ v.toNat < 0x40) := by native_decide
  rw [this v (Play.mem_allBytes _), decide_eq_true_eq]

attribute [local irreducible] last own writes in
theorem load_run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (n : c.p.ram 0x340 = 0)
    (g : Loading c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xAF92 0xF9 loadRanges c.p.ram c' ∧ LoadStep c.p.ram c'.p.ram ∧
      (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, g⟩ := g
  have z : Known none2 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have i176 : i ≤ final := by have := g.room; omega
  have inS : i ∈ states := List.mem_map.2 ⟨i - 81, List.mem_range.2 (by have := g.from81; simp only [final] at *; omega), by have := g.from81; omega⟩
  have go {F : Family} (hF : F ∈ loadFams1 i) {q : Case} (hq : q ∈ F.cases) (hp : Known q.pre c.p.ram)
      (fin : ∀ r', (∀ a, a < 0x800 → inRanges F.writes a = false → r' a = c.p.ram a) → (∃ l ∈ q.posts, Known l r') → Loading r' ∧ (Known none2 r' ∨ Known next6 r')) :
      Thru last.spec V c fun c' => last.Across 0xAF92 0xF9 loadRanges c.p.ram c' ∧ LoadStep c.p.ram c'.p.ram ∧
        (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    have hF' : F ∈ loadFams := List.mem_flatMap.2 ⟨i, inS, hF⟩
    refine (Area.did loads_ok hF' hq h fl rfl hp m).mono fun c' ⟨a, _, post⟩ => ?_
    have a' := across_wider a (w' := loadRanges) fun b hb hw => by
      have := List.all_eq_true.1 (List.all_eq_true.1 loads_within F hF') b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
      rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
      simpa using this
    have := fin _ a.same post
    exact ⟨a', ⟨this.1, a'.same⟩, this.2⟩
  have tk := List.all_eq_true.1 tasks_go i inS
  have left {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known p r := fun d hd => k d (List.mem_append_left _ hd)
  have right {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known q r := fun d hd => k d (List.mem_append_right _ hd)
  have pre {l : Cells} (hl : Known l c.p.ram) : Known (sorted (Map.own i ++ none2 ++ l)) c.p.ram := fun d hd => by
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact (List.mem_append.1 hd).elim (g.own d) (z d)
    · exact hl d hd
  have room := g.room
  by_cases t : taskOf i = 0
  · have e : loadFams1 i = _ := ite_eq_right (not_not_intro t)
    rw [t] at room
    by_cases d : 0x20 ≤ (c.p.ram 0x73D).toNat
    · rw [ite_eq_left d] at room
      have lt : i < final := by omega
      rw [ite_eq_left lt] at e
      have hF : (⟨(0x73D, 0x73D) :: writes i, [⟨sorted (Map.own i ++ none2 ++ [(0x73D, high32)]),
        [none2 ++ Map.own (i + 1) ++ [(0x73D, low32)], next6 ++ Map.own (i + 1) ++ [(0x73D, low32)], none2 ++ Map.own i ++ [(0x73D, high32)]]⟩]⟩ : Family) ∈ loadFams1 i := by
        rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
      refine go hF (List.mem_singleton.2 rfl) (pre fun x hx => by rw [List.mem_singleton.1 hx]; exact mem_high32.2 ⟨d, g.due⟩) ?_
      rw [ite_eq_right (not_not_intro t)] at tk
      have tk' : (taskOf (i + 1)).toNat = 7 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at tk
        exact tk.resolve_left (by omega)
      have next {r' : Ram} (o : Known (Map.own (i + 1)) r') (l : Known [(0x73D, low32)] r') : Loading r' := by
        have l : (r' 0x73D).toNat < 0x20 := mem_low32.1 (l _ (List.mem_singleton.2 rfl))
        exact ⟨i + 1, by have := g.from81; omega, o, by omega, by rw [ite_eq_right (by omega)]; simp only [UInt8.toNat_zero] at room; omega⟩
      rintro r' _ ⟨l, hl, k⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨next (right (left k)) (right k), .inl (left (left k))⟩
      · exact ⟨next (right (left k)) (right k), .inr (left (left k))⟩
      · have l : 0x20 ≤ (r' 0x73D).toNat ∧ (r' 0x73D).toNat < 0x40 := mem_high32.1 (right k _ (List.mem_singleton.2 rfl))
        exact ⟨⟨i, g.from81, right (left k), l.2, by rw [ite_eq_left l.1, t]; exact room⟩, .inl (left (left k))⟩
    · have hF : (⟨[], [⟨sorted (Map.own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ Map.own i ++ [(0x73D, low32)]]⟩]⟩ : Family) ∈ loadFams1 i := by
        rw [e]; exact List.mem_cons_self
      refine go hF (List.mem_singleton.2 rfl) (pre fun x hx => by rw [List.mem_singleton.1 hx]; exact mem_low32.2 (show (c.p.ram 0x73D).toNat < 0x20 by omega)) ?_
      rintro r' _ ⟨l, hl, k⟩
      rw [List.mem_singleton.1 hl] at k
      have l : (r' 0x73D).toNat < 0x20 := mem_low32.1 (right k _ (List.mem_singleton.2 rfl))
      exact ⟨⟨i, g.from81, right (left k), by omega, by rw [ite_eq_right (by omega), t]; simpa using i176⟩, .inl (left (left k))⟩
  · have e : loadFams1 i = _ := ite_eq_left t
    have hF : (⟨writes i, [⟨sorted (Map.own i ++ none2), [none2 ++ Map.own (i + 1), next6 ++ Map.own (i + 1), none2 ++ Map.own i]⟩]⟩ : Family) ∈ loadFams1 i := by
      rw [e]; exact List.mem_singleton.2 rfl
    have tpos : 0 < (taskOf i).toNat := by
      rcases Nat.eq_zero_or_pos (taskOf i).toNat with h | h
      · exact absurd (UInt8.toNat_inj.1 h) t
      · exact h
    have pre' : Known (sorted (Map.own i ++ none2)) c.p.ram := fun d hd => (List.mem_append.1 (mem_sorted hd)).elim (g.own d) (z d)
    refine go hF (List.mem_singleton.2 rfl) pre' ?_
    have off : inRanges (writes i) 0x73D = false := by
      have : ∀ i ∈ states, inRanges (writes i) 0x73D = false := by native_decide
      exact this i inS
    rw [ite_eq_left t] at tk
    have tk' : (taskOf (i + 1)).toNat + 1 = (taskOf i).toNat := by
      simp only [Bool.or_eq_true, beq_iff_eq] at tk
      exact tk.resolve_left (by omega)
    rintro r' same ⟨l, hl, k⟩
    have s := same 0x73D (by decide) off
    have next (o : Known (Map.own (i + 1)) r') : Loading r' :=
      ⟨i + 1, by have := g.from81; omega, o, by rw [s]; exact g.due, by rw [s]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨next (right k), .inl (left k)⟩
    · exact ⟨next (right k), .inr (left k)⟩
    · exact ⟨⟨i, g.from81, right k, by rw [s]; exact g.due, by rw [s]; exact room⟩, .inl (left k)⟩

attribute [local irreducible] last in
/-- **The loader's cut, with the map.** -/
def mapLoadJ : Joint last where
  cut := loadCutM
  eff := LoadStep
  need := Loading
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [loadCutM, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    refine (load_run at_ fl f.mem z g).mono ?_
    rintro c' ⟨a, e, k⟩
    refine ⟨?_, e, fun i hi => ?_⟩
    · rcases k with k | k
      · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩
    · have := List.all_eq_true.1 loads_spare i (List.mem_append_right _ hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact a.same i this.1 this.2

#print axioms mapLoadJ

end Smb.Level.Surface.Home

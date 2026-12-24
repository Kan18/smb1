import Smb.Level.Room.DescentArea
import Smb.Level.Surface.Walk
import Smb.Level.Surface.Near

/-!
# What play has to supply for the start of the descent

`descent` is `near`, the area of play on the surface with the flagpole loaded, with `$0E = 3` and the sets of `startCells`. So a state
that fits `near`, or `walk`, but for `$0E`, and has these cells, fits `descent`.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

deriving instance DecidableEq for VS
deriving instance DecidableEq for Tie

/-- The states of a coin that jumps out of a block; 0 is an empty slot. -/
def coinSet : VS := .set ((List.range 0x30).map Nat.toUInt8)

/-- The cells of which `near` says less than `descent`, besides `$0E` and the count. -/
def startCells : Cells := [(0x750, .set [0xC2]), (0x751, .set [0]), (0x759, .set [0]), (0x760, .set [0]),
  (0x7F8, .set [1, 2, 3, 4, 5, 6, 7, 8, 9]), (0x30, coinSet), (0x31, coinSet), (0x32, coinSet)]

/-- `Area.Between`, but `$0E` is 3. -/
structure Entered (A : Area) (r : Ram) : Prop where
  base : A.Base r
  engine : r 0x0E = 3
  glob : ∀ a, a ≠ 0x0E → (gAt A.G a).mem (r a) = true
  rel : ∀ n, n < A.rels.size → RelOk A.rels[n]! r
  two : r 0x340 = 0 ∨ r 0x773 = 6
  decimal : r 0x1FD &&& 8 = 0

def coinTie : Tie := { cs := [0x30, 0x31, 0x32], vals := [[coinSet, coinSet, coinSet]] }

/-- Relation `s` allows every row of `t`. -/
def tieLe (t s : Tie) : Bool := t.cs == s.cs && t.buf == s.buf && t.vals.all fun vs => s.vals.any fun ws => decide (vs = ws)

theorem tieLe_sound {t s : Tie} (h : tieLe t s = true) {r : Ram} (o : RelOk t r) : RelOk s r := by
  obtain ⟨cs, vals, buf⟩ := t
  obtain ⟨cs', vals', buf'⟩ := s
  simp only [tieLe, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  obtain ⟨⟨row, hr, o1⟩, o2⟩ := o
  obtain ⟨vs, hv, rfl⟩ := List.mem_map.1 hr
  obtain ⟨ws, hw, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h vs hv)
  obtain rfl := of_decide_eq_true e
  exact ⟨⟨_, List.mem_map.2 ⟨vs, hw, rfl⟩, o1⟩, o2⟩

/-- `A` lies within `descent`, but for `$0E`, the count and `startCells`. -/
def startsFrom (A : Area) : Bool :=
  ((List.range 0x800).all fun n => n == 0x0E || n == 0x6DE || startCells.any (·.1 == n.toUInt16) ||
    (gAt A.G n.toUInt16).sub (gAt descent.G n.toUInt16)) &&
  A.rels.size == 7 && ((List.range 7).all fun n => tieLe A.rels[n]! descent.rels[n]!) &&
  decide (descent.world = A.world ∧ descent.level = A.level)

theorem start_sets : ((0x0E, VS.set [3]) :: (0x6DE, .set [0x30]) :: startCells).all (fun d => d.2.sub (gAt descent.G d.1)) = true := by native_decide
theorem descent_rels : descent.rels.size = 8 := by native_decide
theorem descent_coin : descent.rels[7]! = coinTie := by native_decide
theorem descent_size : descent.G.size ≤ 0x800 := by native_decide

/-- **The area at the start of the descent.** -/
theorem Entered.between {A : Area} (from_ : startsFrom A = true) {r : Ram} (h : Entered A r) (count : r 0x6DE = 0x30)
    (cells : ∀ d ∈ startCells, d.2.mem (r d.1) = true) : descent.Between r := by
  simp only [startsFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at from_
  obtain ⟨⟨⟨wider, size⟩, ties⟩, w, l⟩ := from_
  have all : ∀ d ∈ (0x0E, VS.set [3]) :: (0x6DE, .set [0x30]) :: startCells, d.2.mem (r d.1) = true := by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · show (VS.set [3]).mem (r 0x0E) = true
      rw [h.engine]; rfl
    rcases List.mem_cons.1 hd with rfl | hd
    · show (VS.set [0x30]).mem (r 0x6DE) = true
      rw [count]; rfl
    · exact cells d hd
  have set_ {d : UInt16 × VS} (hd : d ∈ (0x0E, VS.set [3]) :: (0x6DE, .set [0x30]) :: startCells) : (gAt descent.G d.1).mem (r d.1) = true :=
    VS.sub_sound (List.all_eq_true.1 start_sets d hd) (all d hd)
  refine ⟨⟨?_, fun a => ?_, fun n hn => ?_⟩, h.two, h.decimal⟩
  · obtain ⟨b1, b2, b3, b4⟩ := h.base
    exact ⟨b1, b2, by rw [w]; exact b3, by rw [l]; exact b4⟩
  · by_cases ha : a < 0x800
    · by_cases e1 : a = 0x0E
      · rw [e1]; exact set_ List.mem_cons_self
      by_cases e2 : a = 0x6DE
      · rw [e2]; exact set_ (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases e3 : ∃ d ∈ startCells, (d.1 == a) = true
      · obtain ⟨d, hd, e⟩ := e3
        obtain rfl := beq_iff_eq.1 e
        exact set_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      have k := List.all_eq_true.1 wider a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at k
      rcases k with ((k | k) | ⟨d, hd, k⟩) | k
      · exact absurd (UInt16.toNat_inj.1 k) e1
      · exact absurd (UInt16.toNat_inj.1 k) e2
      · exact absurd ⟨d, hd, beq_iff_eq.2 k⟩ e3
      · exact VS.sub_sound k (h.glob a e1)
    · rw [gAt_out descent_size ha]; rfl
  · rw [descent_rels] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with lt | rfl
    · exact tieLe_sound (List.all_eq_true.1 ties n (List.mem_range.2 lt)) (h.rel n (by rw [size]; exact lt))
    · rw [descent_coin]
      refine ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => ?_⟩, fun h => (by cases h)⟩
      have hd : d ∈ [(0x30, coinSet), (0x31, coinSet), (0x32, coinSet)] := hd
      refine cells d ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [startCells]

/-- Play on the surface, before the flagpole is loaded and after. -/
theorem walk_starts : startsFrom walk = true := by native_decide
theorem near_starts : startsFrom near = true := by native_decide

#print axioms Entered.between
#print axioms walk_starts
#print axioms near_starts
end Smb.Level.Room

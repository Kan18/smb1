import Smb.Level.Surface.BedCellsRun
import Smb.Level.Surface.RiseHead

/-!
# What is at his head, as far as rows 8 to 11 say it

* `Mapping.firm`: nothing soft (`soft`: bricks, blocks, coins) in rows 8 to 10, but for the brick in column 205, which is not in his reach when it is there.
* `Mapping.coins`, `Mapping.open`: no coin (`$C2`, `$C3`) in rows 8 to 11, and no hidden block (`$5F`, `$60`).
* `Base.head`: from pixel 3136 to 3159 his head finds nothing in rows 8 to 10. That is with `$CE` at least `$9C` big and standing, at least `$8E` small or crouching.
  Higher up his head is in rows 0 to 7, of which this file says nothing.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r : Ram}

theorem brow_rows : (headRows.all fun a => Bed.lowCells.any fun n => n.toUInt16 == a && ((Bed.withBrick n).all fun v => !(v.toUInt8 == 0xC2) && !(v.toUInt8 == 0xC3) &&
    (!soft v.toUInt8 || a == 0x5AD))) = true := by native_decide

theorem Celled.brow (h : Celled r) {a : UInt16} (ha : a ∈ headRows) : r a ≠ 0xC2 ∧ r a ≠ 0xC3 ∧ (soft (r a) = false ∨ a = 0x5AD) := by
  obtain ⟨n, hn, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 brow_rows a ha)
  rw [Bool.and_eq_true, beq_iff_eq] at t
  obtain ⟨rfl, t⟩ := t
  obtain ⟨v, hv, e⟩ := List.mem_map.1 (h.low hn)
  have := List.all_eq_true.1 t v hv
  simpa [← e, and_assoc] using this

/-- Nothing soft outside columns 10 to 15 of the first half; and none at all, or he is not under those. These are the two fields of `Firm`. -/
theorem Mapping.firm (h : Mapping r) (s : shown (hc r) = true) (low : 0 < Scroll.screen r) (world : Scroll.screen r < 0xFF00) (short : place r < 3155) :
    (∀ a ∈ headRows78, soft (r a) = false) ∧ ((∀ a ∈ headRows, soft (r a) = false) ∨ r 0x6D &&& 1 = 1 ∨ r 0x86 < 0x98) := by
  constructor
  · intro a ha
    obtain ⟨m, n⟩ := List.mem_filter.1 ha
    exact (h.celled.brow m).2.2.resolve_right fun e => by subst e; revert n; decide
  · by_cases a : ahead r < 3264
    · refine .inl fun x hx => (h.celled.brow hx).2.2.elim id fun e => ?_
      subst e
      have t : ((Bed.poled 0x5AD).all fun v => !soft v.toUInt8) = true := by native_decide
      obtain ⟨v, hv, e⟩ := List.mem_map.1 (h.celled.plain a)
      simpa [← e] using List.all_eq_true.1 t v hv
    · right
      have g := h.charts.timely.keel.gap
      have p := (shown_right s low world).1
      rw [place_split] at p short
      have := (r 0x86).toNat_lt
      rcases (by omega : (r 0x6D).toNat = 11 ∨ (r 0x6D).toNat = 12) with e | e
      · exact .inl (by rw [show r 0x6D = 11 from UInt8.toNat_inj.1 e]; decide)
      · exact .inr (UInt8.lt_iff_toNat_lt.2 (show _ < 0x98 by omega))

theorem rest_split : (restRows.all fun a => decide (a ∈ headRows) || (Bed.early.any fun n => n.toUInt16 == a) || Bed.later.any fun n => n.toUInt16 == a &&
    Map.tells Bed.extra (a, .set [0, 0x54])) = true := by native_decide

/-- **No coin in rows 8 to 11**, anywhere in the block buffer. -/
theorem Mapping.coins (h : Mapping r) : ∀ a ∈ restRows, r a ≠ 0xC2 ∧ r a ≠ 0xC3 := by
  intro a ha
  have t := List.all_eq_true.1 rest_split a ha
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at t
  rcases t with (t | ⟨n, hn, rfl⟩) | ⟨n, _, rfl, t⟩
  · exact ⟨(h.celled.brow t).1, (h.celled.brow t).2.1⟩
  · rw [h.charts.bedded.early hn]; decide
  · have := Map.tells_mem t h.charts.bedded.1
    simp only [VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> decide

/-- What ends his collision or keeps his speed when his head finds it: a coin, or a hidden block. -/
def catches (u : UInt8) : Bool := u == 0xC2 || u == 0xC3 || u == 0x5F || u == 0x60
theorem open_rows : (headRows.all fun a => Bed.lowCells.any fun n => n.toUInt16 == a && (Bed.withBrick n).all fun v => !catches v.toUInt8) = true := by native_decide

/-- **No coin and no hidden block in rows 8 to 11**, anywhere in the block buffer. -/
theorem Mapping.open (h : Mapping r) : ∀ a ∈ restRows, catches (r a) = false := by
  intro a ha
  have t := List.all_eq_true.1 rest_split a ha
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at t
  rcases t with (t | ⟨n, hn, rfl⟩) | ⟨n, _, rfl, t⟩
  · obtain ⟨n, hn, u⟩ := List.any_eq_true.1 (List.all_eq_true.1 open_rows a t)
    rw [Bool.and_eq_true, beq_iff_eq] at u
    obtain ⟨rfl, u⟩ := u
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (h.celled.low hn)
    rw [← e]
    simpa using List.all_eq_true.1 u v hv
  · rw [h.charts.bedded.early hn]; decide
  · have := Map.tells_mem t h.charts.bedded.1
    simp only [VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> decide

theorem Base.head (b : Base r) {x y dy : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x58) (hd : dy = 4 ∨ dy = 0x12) (lo : 0xA0 ≤ y + dy) (hi : y < 0xB5) : r (cellAt x y 8 dy) = 0 := by
  have f : footing (cellAt x y 8 dy) = true ∧ poleMap (cellAt x y 8 dy) = 0 := by
    rcases hd with rfl | rfl <;> (unfold footing poleMap cellAt; constructor <;> bv_decide)
  rw [b _ f.1, f.2]

#print axioms Mapping.firm
#print axioms Mapping.coins
#print axioms Mapping.open
#print axioms Base.head
end Smb.Level.Surface

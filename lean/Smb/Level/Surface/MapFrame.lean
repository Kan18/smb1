import Smb.Level.Surface.MapKit
import Smb.Level.Surface.MapSteps
import Smb.Level.Surface.CastleWall
import Smb.Level.Play.Frame

/-!
# A frame keeps the map, once the checks of `mapped` have passed

`map_frame` is `Area.Checks.frame` for `mapped`, with `Mapped` read off the memory condition. Its hypothesis `K` is the list of the frame
checks (`Area.Checks`); none of the six tails and eighteen heads is proved for `mapped` yet, so everything here that takes `K` is conditional.
-/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride Fall
open Smb.Bound.Opening33 (X)

theorem rows_tell : (mapped.rels[7]!.rows.all fun l => (List.range (lastState + 1)).any fun i =>
    (own i ++ (tiles i).filter (·.1 < 0x5B0)).all (tells l)) = true := by native_decide
theorem rels_size : mapped.rels.size = 8 := by native_decide

/-- The memory condition says the map. -/
theorem mapped_of {r : Ram} (m : mapped.Mem r) : Mapped r := by
  obtain ⟨⟨l, hl, h⟩, _⟩ := m.rel 7 (by rw [rels_size]; decide)
  obtain ⟨i, hi, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 rows_tell l hl)
  exact ⟨i, Nat.le_of_lt_succ (List.mem_range.1 hi), fun d hd => tells_mem (List.all_eq_true.1 t d hd) h⟩

variable {F : Nat → X → Nat → Prop} {N n b l : Nat}

/-- **One frame**: from the first state of the frame to the next, with the map, his conditions and the loader's place. -/
theorem map_frame (K : mapped.Checks mapKit) (R : Runner 3155 N F) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + 3155 * 256) (hn : n < N)
    {c : Plan.Core} (he : Entry mapped.Between c) (B : Before F n c.p.ram) (e6 : ¬ Down c.p.ram) (T : Truck True mapped.listEnd b 2683 l c.p.ram)
    (hb : b + 3 ≤ 3279) (hl : l + 3 < 0xFF00) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧
      Entry (fun r => mapped.Between r ∧ Mapped r ∧ Before F (n + 1) r ∧ Truck True mapped.listEnd (b + 3) 2683 (l + 3) r ∧ Sinks r) c' := by
  have h := K.frame R hN hn he B e6 T (fun _ => hb) hl
  rw [mapped_spec] at h
  refine ⟨h.1, fun m c' t => ?_⟩
  obtain ⟨h1, e⟩ := h.2 m c' t
  exact ⟨h1, { e with ram := ⟨e.ram.1, mapped_of e.ram.1.mem, e.ram.2.1.1, e.ram.2.1.2, e.ram.2.2⟩ }⟩

/-- The cell `a` of the loader in state `i`. -/
def value (i : Nat) (a : UInt16) : UInt8 := match cellVS (own i) a with
  | some (.set [v]) => v
  | _ => 0
/-- The columns of the first 81 states, with those of the pair in work, end at column 204. -/
theorem early_rows : ((List.range 81).all fun i => ([0x71F, 0x725, 0x726] : List UInt16).all (fun a => tells (own i) (a, .set [value i a])) &&
    decide (16 * (16 * (value i 0x725).toNat + (value i 0x726).toNat +
      if value i 0x71F = 0 then 0 else if (value i 0x71F).toNat ≤ 4 then 1 else 2) ≤ 3264)) = true := by native_decide

/-- **How many calls are done**: with the loader at pixel 3300 or more, and at most 35 pixels scrolled since the last pair of columns, it has
made 81 calls at least, so `Clear` holds (`state_clear`, `mapped_clear`). -/
theorem enough {i : Nat} {r : Ram} (h : Known (own i) r) (a : 3300 ≤ ahead r) (s : (r 0x73D).toNat ≤ 35) : 81 ≤ i := by
  refine Nat.le_of_not_lt fun lt => ?_
  have e := List.all_eq_true.1 early_rows i (List.mem_range.2 lt)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  have v (x : UInt16) (hx : x ∈ ([0x71F, 0x725, 0x726] : List UInt16)) : r x = value i x := by
    simpa [VS.mem] using tells_mem (e.1 x hx) h
  have e2 := e.2
  rw [← v 0x71F (by decide), ← v 0x725 (by decide), ← v 0x726 (by decide)] at e2
  unfold ahead rest Smb.Sum.column at a
  omega

theorem clear_rows : ((List.range 0x800).all fun a => !gap a.toUInt16 || (List.range (lastState + 1)).all fun i => decide (i < 81) ||
    tells (own i ++ (tiles i).filter (·.1 < 0x5B0)) (a.toUInt16, .set [0])) = true := by native_decide
/-- **No wall before the castle**, in every state of `mapped` in which the loader is that far. -/
theorem mapped_clear {r : Ram} (h : Mapped r) (a : 3300 ≤ ahead r) (s : (r 0x73D).toNat ≤ 35) : Clear r := by
  obtain ⟨i, hi, k⟩ := h
  have k : Known (own i ++ (tiles i).filter (·.1 < 0x5B0)) r := k
  have n := enough (i := i) (fun d hd => k d (List.mem_append_left _ hd)) a s
  intro x hx
  have lt : x < 0x800 := by unfold gap at hx; bv_decide
  have t := List.all_eq_true.1 clear_rows x.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show x.toNat.toUInt16 = x from UInt16.ofNat_toNat] at t
  simp only [hx, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have t := tells_mem ((t i (List.mem_range.2 (Nat.lt_succ_of_le hi))).resolve_left (by omega)) k
  simpa [VS.mem] using t

#print axioms enough
#print axioms mapped_clear
#print axioms mapped_of
#print axioms map_frame
end Smb.Level.Surface.Map

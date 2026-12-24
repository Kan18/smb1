import Smb.Level.Surface.DueLoader
import Smb.Level.Surface.MapSteps

/-! # The loader's cut in `dryWalk` and in `dryNear`, with what it does -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- The cases behind the end of the object list. -/
def afterCases : List Cells := (List.range 26).flatMap fun c => (List.range 8).map fun t => afterCells (202 + c) t

theorem late_limits : (dryNear.late afterCases).limitsOk = true := by native_decide
theorem late_fits : (afterCases.all fun cs => (dryNear.late afterCases).loadFitsAt cs) = true := by native_decide
theorem near_tidy : (dryNear.rels[3]!.rows.all fun l => Map.tells l (0x726, .set ((List.range 16).map Nat.toUInt8))) = true := by native_decide
theorem near_rels : dryNear.rels.size = 7 := by native_decide
theorem near_list : (gAt dryNear.G 0x72C).mem 0xFF = false := by native_decide
theorem walk_list : (gAt dryWalk.G 0x72C).mem 0xFF = false := by native_decide

theorem near_col {r : Ram} (m : dryNear.Mem r) : (r 0x726).toNat < 16 := by
  obtain ⟨⟨l, hl, h⟩, _⟩ := m.rel 3 (by rw [near_rels]; decide)
  have := Map.tells_mem (List.all_eq_true.1 near_tidy l hl) h
  simp only [VS.mem, List.contains_iff_mem, List.mem_map, List.mem_range] at this
  obtain ⟨x, hx, e⟩ := this
  rw [← e]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega

/-- Behind the end of the list, in the columns up to 227. -/
def After (r : Ram) : Prop := r 0x72C = 0x62 ∧ 202 ≤ Smb.Sum.column r ∧ Smb.Sum.column r ≤ 227 ∧ (r 0x71F).toNat ≤ 7

theorem late_case (r : Ram) (m : (dryNear.late afterCases).Mem r) (h : After r) :
    ∃ cs, (dryNear.late afterCases).loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨_, List.all_eq_true.1 late_fits _ ?_, late_known h1 (near_col (late_mem.1 m))⟩
  exact List.mem_flatMap.2 ⟨Smb.Sum.column r - 202, List.mem_range.2 (by omega), List.mem_map.2 ⟨(r 0x71F).toNat, List.mem_range.2 (by omega), by
    rw [show 202 + (Smb.Sum.column r - 202) = Smb.Sum.column r by omega]⟩⟩

def walkLoad : Joint dryWalk :=
  loadJoint0 dryWalk dryWalk_limits (fun r => r 0x725 ≤ 11 ∧ r 0x72C ≠ 0x62) (fun _ _ h => ⟨_, dryWalk_loads, pageCells_mem h.1⟩) (Area.loads dryWalk_loader) [] rfl

def walkDock : Dock dryWalk where
  load := walkLoad.either walkLoad rfl
  cut := rfl
  eff x y h := by
    have go (n : walkLoad.need x) (e : walkLoad.eff x y) : Undue x y ∨ Served x y := by
      refine e.1.imp id fun b => ?_
      rw [dryWalk_end, dryWalk_last] at b
      exact b.early n.2 fun f => by have := h.1.glob 0x72C; rw [f, walk_list] at this; cases this
    exact h.2.elim (fun h => go h.1 h.2) fun h => go h.1 h.2

def nearLoad : Joint dryNear :=
  loadJoint0 dryNear dryNear_limits (fun r => r 0x72C ≠ 0x62)
    (fun r _ _ => ⟨_, dryNear_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads dryNear_loader) [] rfl
def lateLoad (E : (dryNear.late afterCases).Loads) : Joint dryNear := (loadJoint0 (dryNear.late afterCases) late_limits After late_case E [] rfl).back

def nearDock (E : (dryNear.late afterCases).Loads) : Dock dryNear where
  load := nearLoad.either (lateLoad E) late_cut
  cut := rfl
  eff x y h := by
    have f : x 0x72C ≠ 0xFF := fun f => by have := h.1.glob 0x72C; rw [f, near_list] at this; cases this
    rcases h.2 with ⟨n, e⟩ | ⟨n, e⟩
    · refine e.1.imp id fun b => ?_
      rw [dryNear_end, dryNear_last] at b
      exact b.early n f
    · have n : After x := n
      exact e.1.imp id fun b => Tasked.late b n.2.1 f

/-- The docks find what they need. -/
theorem walk_need (x : Ram) (h : Moored dryWalkKit x) : walkDock.load.need x :=
  .inl ⟨dryWalkKit.stage x h.2.1, by rw [← dryWalk_end]; exact (h.2.1 trivial).1⟩
theorem near_need (E) (x : Ram) (h : Moored dryNearKit x) : (nearDock E).load.need x := by
  obtain ⟨g, _, s⟩ := h
  by_cases e : x 0x72C = 0x62
  · refine .inr ⟨e, g.over e, ?_, g.task⟩
    have := g.gap
    have s : Scroll.screen x < 3155 := s
    unfold ahead at this; omega
  · exact .inl e
end Smb.Level.Surface.Due

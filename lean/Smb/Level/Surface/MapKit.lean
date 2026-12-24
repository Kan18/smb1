import Smb.Level.Surface.MapArea

/-! # What `mapped` supplies to a frame: as `near`, with the loader's own check in two cases -/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride

set_option maxRecDepth 100000 in
theorem loader1 : (withEntries [part1]).routineOk (mapLoader part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem loader2 : (withEntries [part2]).routineOk (mapLoader part2) 0xAF92 0xF9 = true := by native_decide
theorem mapped_limits : mapped.limitsOk = true := by native_decide
theorem mapped_push : mapped.pushOk = true := by native_decide
theorem mapped_fits : ([part1, part2].all fun cs => mapped.loadFitsAt cs) = true := by native_decide
theorem mapped_near : mapped.widensTo near = true := by native_decide
theorem mapped_last : mapped.lastCol = 224 := by native_decide
theorem mapped_spec : mapped.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

theorem ext_eq (cs : List Cells) : (withEntries cs).ext[0]! =
    { base.ext[0]! with entries := base.ext[0]!.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } } := by
  simp only [withEntries, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases base.ext[0]? <;> rfl

/-- The loader's entries for `mapped` are those of the two cases. -/
theorem pieces : ∀ e ∈ mapped.ext[0]!.entries, e ∈ (withEntries [part1]).ext[0]!.entries ∨ e ∈ (withEntries [part2]).ext[0]!.entries := by
  intro e he
  rw [mapped, ext_eq] at he
  rw [ext_eq, ext_eq]
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inl (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩)
  · exact .inr (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩)

/-- The loader's proof for `mapped`, put together from the two cases. -/
theorem mapped_loads : mapped.Loads := by
  intro c code off b rel ⟨e, he, hold⟩
  have p := pieces e he
  have l1 := Area.loads loader1 c code off b
  have l2 := Area.loads loader2 c code off b
  rw [ext_eq] at l1 l2 p
  rw [mapped, ext_eq] at rel hold ⊢
  rw [ext_eq] at p
  exact p.elim (fun p => l1 rel ⟨e, p, hold⟩) fun p => l2 rel ⟨e, p, hold⟩

theorem mapped_ext (i : Nat) (hi : i < mapped.ext.size) : ProcSpec mapped.spec V mapped.rels mapped.G mapped.Base mapped.ext[i]! := by
  have s : mapped.ext.size = 1 := by native_decide
  obtain rfl : i = 0 := by omega
  exact fun c code off b rel hold => (mapped_loads c code off b rel hold).mono fun _ h => h.1

/-- With the loader short of pixel 3280 it is in page `$B` or before it, or in page `$C` before column 205. -/
def Short (r : Ram) : Prop := (r 0x725).toNat ≤ 11 ∨ r 0x725 = 12 ∧ (r 0x726).toNat ≤ 12

theorem short_of {fin : UInt8} {r : Ram} (p : Behind fin 3279 r) : Short r := by
  have := p.2
  unfold ahead Smb.Sum.column at this
  by_cases h : (r 0x725).toNat ≤ 11
  · exact .inl h
  · exact .inr ⟨UInt8.toNat_inj.1 (show _ = 12 by omega), by omega⟩

theorem low_mem {u : UInt8} {n : Nat} (h : u.toNat ≤ n) : (VS.set ((List.range (n + 1)).map Nat.toUInt8)).mem u = true := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat, Nat.lt_succ_of_le h, UInt8.ofNat_toNat⟩

theorem short_fits (r : Ram) (h : Short r) : ∃ cs, mapped.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 mapped_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨part1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact low_mem h
  · refine ⟨part2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact low_mem h2

def mapKit : mapped.Kit 2683 3279 where
  lim := mapped_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := mapped_push
  scroll := by native_decide
  free := by native_decide
  need := Short
  fits := short_fits
  loads := mapped_loads
  keeps := by native_decide
  watch := True
  stage _ p := short_of (p trivial)
  room _ := by rw [mapped_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint mapped
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint mapped mapped_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt mapped.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

theorem map_first : mapped.startOk allCells = true := by native_decide
theorem map_gate : ∃ h, mapped.gateOk h allCells = true := ⟨nearHints, by native_decide⟩
theorem map_low : (gAt mapped.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Surface.Map

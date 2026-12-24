import Smb.Level.Surface.UnitCross

/-!
# Above the screen the collision does nothing

With `$B5` = 0 the routine at `$DC64` returns at its test of `$B5`, before it looks at a block; before that it may set his state `$1D` to 1 or 2. The rest of his routine, to `$AEF6`,
may clear a bit of `$3C4`. Every other cell stays, but for the stack below `$1F8`.

`sky_goes` says so for any area `A` that passes the check `skyOk`, with nothing asked of his place or of `$0E`. `sky_run` is the area `late`, and `above` is the hypothesis `Above` of
`UnitCross`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Soon

/-- All that is written from `$B15A` to `$AEF6`: his state, his sprite's attributes, the stack. -/
def skyW : List (UInt16 × UInt16) := [(0x1D, 0x1D), (0x3C4, 0x3C4), (0x1E0, 0x1F7)]
/-- Every other cell is followed. -/
def sky : Follow := { held := ((List.range 0x800).map Nat.toUInt16).filter fun a => !inRanges skyW a, loose := [(0x1D, .set [1, 2])] }
/-- The return address of his routine, and that he is above the screen. -/
def skyC : Cells := [(0xB5, .set [0]), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])]
def skyOk (A : Area) (hints : String) : Bool :=
  A.tripOk hints (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with cells := [] }])) none sky [] [{ extEntry 0xB15A 0xF7 with cells := skyC }] []

theorem sky_held {a : UInt16} (h : a < 0x800) (w : inRanges skyW a = false) : a ∈ sky.held := by
  have n : a.toNat < 0x800 := UInt16.lt_iff_toNat_lt.1 h
  unfold sky
  simp only [List.mem_filter, List.mem_map, List.mem_range, w, Bool.not_false, and_true]
  exact ⟨a.toNat, n, UInt16.ofNat_toNat⟩

/-- **Above the screen the collision does nothing**, in any area that passes the check. -/
theorem sky_goes {A : Area} {hints : String} (hl : A.limitsOk = true) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!)
    (ok : skyOk A hints = true) {c : Plan.Core} (h : At 0xB15A 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (k : Has skyC c.p.ram) :
    Thru A.spec V c fun d => At 0xAEF6 0xF9 d ∧ d.p.regs.p &&& 0x3C = 0x24 ∧ A.Mem d.p.ram ∧ (∀ a < 0x800, inRanges skyW a = false → d.p.ram a = c.p.ram a) ∧
      (d.p.ram 0x1D = c.p.ram 0x1D ∨ d.p.ram 0x1D = 1 ∨ d.p.ram 0x1D = 2) := by
  have f : A.Fit { extEntry 0xB15A 0xF7 with cells := skyC } c :=
    ⟨h.code, h.nmiOff, ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, k, m.glob, fun _ _ => rfl⟩, m⟩
  refine (Area.trip (js := []) hl ext _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f trivial).mono ?_
  intro d T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, g⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨⟨g.hold.pc, g.code, g.hold.bad, g.hold.i, g.ctrl, g.hold.sp⟩, mem_flags _ g.hold.p, g.mem, fun a ha w => t.2.1 a (sky_held ha w), ?_⟩
    exact (t.2.2 (0x1D, .set [1, 2]) (List.mem_singleton.2 rfl)).imp id fun k => by simpa [VS.mem] using k

/-- `$DC64` sets `$1D` to 2 if it is 0 or 3, and leaves 1 and 2: its values are kept apart there. -/
def skyR : String := lastHints ++ "\nsplitcb 1d dc64 dc86 1 2 3\n"
set_option maxRecDepth 100000 in
/-- The check for the area `late`. -/
theorem sky_ok : skyOk late skyR = true := by native_decide

/-- **The same in `late`.** -/
theorem sky_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has skyC c.p.ram) :
    Thru late.spec V c fun d => Here 0xAEF6 0xF9 .top d ∧ (∀ a < 0x800, inRanges skyW a = false → d.p.ram a = c.p.ram a) ∧
      (d.p.ram 0x1D = c.p.ram 0x1D ∨ d.p.ram 0x1D = 1 ∨ d.p.ram 0x1D = 2) :=
  (sky_goes late_limits (Area.routine late_loader) sky_ok h.here h.flags h.mem k).mono fun _ ⟨a, b, m, s, t⟩ => ⟨⟨a, b, m, rfl⟩, s, t⟩

private theorem out_ok : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ coinCells ++ timeCells ++ allKept.held ++
    [0x0E, 0xB5, 0xCE, 0x416, 0x6D, 0x86, 0x400, 0x09, 0x747, 0x756, 0x71A, 0x71B, 0x71C, 0x71D, 0x4AC, 0x4AE]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by
  native_decide

/-- **`Above` of `UnitCross`**, whatever his pixel is. -/
theorem above_any {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (st : Has stSteer c.p.ram) (z : c.p.ram 0xB5 = 0) :
    Thru late.spec V c fun d => Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Swept c.p.ram d.p.ram := by
  have b := behind_of k st
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run h kc).mono fun d ⟨h', s, _⟩ => ?_
  have e := clear_of s out_ok
  have e8 : d.p.ram 0x0E = 8 := (e _ (by simp)).trans (by simpa [VS.mem] using st (0x0E, .set [8]) (by simp [stSteer]))
  refine ⟨h', fun (x : UInt16 × VS) hx => ?_, fun a ha => e a (by simp [ha]), .inl e8, fun _ => ?_, fun _ => .inl ?_, fun co a ha => ?_, fun n H => H.same fun a ha => e a (by simp [ha]),
    fun a ha => e a (by simp [ha]), fun a ha => e a ?_, fun _ => .inl ?_, fun a ha => e a ?_⟩
  · rw [e x.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hx))))))]
    exact b x (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hx))))
  · unfold tall; rw [e 0xB5 (by simp), e 0xCE (by simp), e 0x416 (by simp)]; exact UInt32.le_refl _
  · unfold placeR; rw [e 0x6D (by simp), e 0x86 (by simp), e 0x400 (by simp)]; exact Int.le_refl _
  · rw [e a (by simp [ha])]; exact co a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp
  · rw [e 0x6D (by simp), e 0x86 (by simp)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **`Above` holds.** -/
theorem above : Above := fun _ h k st _ z _ => above_any h k st z

#print axioms sky_goes
#print axioms above
end Smb.Level.Surface.Steer

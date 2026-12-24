import Smb.Level.Surface.LaneCull
import Smb.Level.Surface.LaneKit
import Smb.Level.Surface.LateNear

/-!
# A goomba that is left is not far right of the screen

`Within k r`: a goomba in its row is less than 73 pixels right of the screen's right edge. `cull_run`: the end of its turn, `$D67A` to `$D6D5`, sees to it.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

variable {r r' : Ram} {c : Plan.Core} {k : Foe}

/-- The screen's right edge belongs to the left one, which is not at the level's start nor at the end of the 16 bits. -/
def Screened (r : Ram) : Prop := r 0x71A < 0x40 ∧ 73 ≤ 256 * (r 0x71A).toNat + (r 0x71C).toNat ∧ 256 * (r 0x71B).toNat + (r 0x71D).toNat = 256 * (r 0x71A).toNat + (r 0x71C).toNat + 255
def Within (k : Foe) (r : Ram) : Prop := Has (rowOn k rowHeight) r → Screened r → 256 * (r k.page).toNat + (r k.pixel).toNat < 256 * (r 0x71B).toNat + (r 0x71D).toNat + 73

def edges : List UInt16 := [0x71A, 0x71B, 0x71C, 0x71D]
theorem Screened.same (h : Screened r) (e : ∀ a ∈ edges, r' a = r a) : Screened r' := by
  unfold Screened; rw [e 0x71A (by simp [edges]), e 0x71B (by simp [edges]), e 0x71C (by simp [edges]), e 0x71D (by simp [edges])]; exact h
theorem Within.same (h : Within k r) (on : Has (rowOn k rowHeight) r' → Has (rowOn k rowHeight) r) (p : r' k.page = r k.page) (x : r' k.pixel = r k.pixel) (e : ∀ a ∈ edges, r' a = r a) : Within k r' := fun g s => by
  rw [p, x, e 0x71B (by simp [edges]), e 0x71D (by simp [edges])]; exact h (on g) (s.same fun a ha => (e a ha).symm)

/-- What `Within` reads. -/
def withinCells (k : Foe) : List UInt16 := (rowOn k rowHeight).map (·.1) ++ [k.page, k.pixel] ++ edges
theorem Within.keep (h : Within k r) (e : ∀ a ∈ withinCells k, r' a = r a) : Within k r' :=
  h.same (fun g => g.same fun d hd => (e _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd)))).symm)
    (e _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))) (e _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))) fun a ha => e a (List.mem_append_right _ ha)
theorem Within.none (n : ¬ Has (rowOn k rowHeight) r) : Within k r := fun g => absurd g n

theorem cull_codes : Smb.Routine.codeMatches (fun a => Smb.Slice.rom (a + 0x8000)) 0x4998 eraseBytes = true ∧ Smb.Routine.codeMatches (fun a => Smb.Slice.rom (a + 0x8000)) 0x567A cullBytes = true := by native_decide

/-- `Area.steps` in `late`, at the first visit of its end. -/
theorem steps_at {hints : String} {tl : Cells} {pc e : UInt16} {kept : List UInt16} {pre : Cells} {posts : List Cells}
    (hp : late.stepsOk hints k tl pc e kept pre posts = true) (T : late.Turn k tl pc c) (h : Known pre c.p.ram) :
    Thru late.spec (e :: V) c fun c' => late.Turn k tl e c' ∧ (∃ l ∈ posts, Known l c'.p.ram) ∧ ∀ a ∈ kept, c'.p.ram a = c.p.ram a := by
  simp only [Area.stepsOk, Bool.and_eq_true] at hp
  obtain ⟨low, hp⟩ := hp
  have hw : ∀ a ∈ kept, inRanges (keepAll kept) a = false := fun a ha => keepAll_out ha
  generalize keepAll kept = w at hp hw
  refine (did_at hp (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) T.here T.flags (by simp [VS.mem, T.slot]) (fun d hd => (h.app T.tail) d (mem_sorted hd)) T.mem).mono ?_
  rintro c' ⟨a, x, l, hl, post⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact ⟨⟨a.here, a.flags, by simpa [VS.mem] using x, a.mem, fun d hd => post d (List.mem_append_right _ hd)⟩, ⟨l', hl', fun d hd => post d (List.mem_append_left _ hd)⟩,
    fun i hi => a.same i (of_decide_eq_true (List.all_eq_true.1 low i hi)) (hw i hi)⟩

theorem slot_cells : ∀ k : Foe, k ∈ ([0, 1] : List Foe) → k.x < 5 ∧ (0x0F + k.x).toUInt16 &&& 0x7FF = k.on ∧ (0x16 + k.x).toUInt16 &&& 0x7FF = k.kind ∧ (0x1E + k.x).toUInt16 &&& 0x7FF = k.state ∧
    (0x6E + k.x).toUInt16 &&& 0x7FF = k.page ∧ (0x87 + k.x).toUInt16 &&& 0x7FF = k.pixel := by decide

/-- **The end of a goomba's turn**: it is erased, or not far right of the screen. -/
theorem cull_run {tl : Cells} {m : List UInt16} (hk : k ∈ ([0, 1] : List Foe)) (C : cullOk k tl m = true) (T : late.Turn k tl 0xD67A c) (i : InRow k rowHeight c.p.ram) :
    Thru late.spec V c fun c' => late.Turn k tl 0xD6D5 c' ∧ InRow k rowHeight c'.p.ram ∧ Within k c'.p.ram ∧ ∀ a ∈ m ++ still, c'.p.ram a = c.p.ram a := by
  obtain ⟨q, hq, g⟩ := i
  have go := steps_at (List.all_eq_true.1 C q hq) T g
  have ed {c' : Plan.Core} (e : ∀ a ∈ m ++ still, c'.p.ram a = c.p.ram a) : ∀ a ∈ edges, c'.p.ram a = c.p.ram a := fun a ha =>
    e a (List.mem_append_right _ ((by decide : ∀ a ∈ edges, a ∈ still) a ha))
  have row {l : Cells} (hl : l ∈ [q, offFoe k]) : l ∈ [rowOn k rowHeight, deadFoe k, offFoe k] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hq ⊢
    rcases hl with rfl | rfl
    · exact hq
    · exact .inr (.inr rfl)
  -- nothing in its row behind it
  have out {l : Cells} {r : Ram} (h : l = deadFoe k ∨ l = offFoe k) (w : Known l r) : ¬ Has (rowOn k rowHeight) r := fun g => by
    have on := g (k.on, .set [1]) (by simp [rowOn])
    have st := g (k.state, .set [0, 4]) (by simp [rowOn])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at on st
    rcases h with rfl | rfl
    · have := w (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]) (by simp [deadFoe])
      rcases st with e | e <;> simp [VS.mem, e] at this
    · have := w (k.on, .set [0]) (by simp [offFoe]); simp [VS.mem, on] at this
  by_cases live : q = rowOn k rowHeight ∧ Screened c.p.ram
  · obtain ⟨rfl, S⟩ := live
    obtain ⟨s5, a1, a2, a3, a4, a5⟩ := slot_cells k hk
    have val := go.value (b := 0xD6D5) (F := 0 + 60) (Z := fun s => s.ram k.on = 0 ∨ rightOkB s.ram k.x = true ∨ s.ram k.state = 5) List.mem_cons_self (fun _ h => h.1.here.pc) (by
      have hs := S.1; have h1 := S.2.1; have h2 := S.2.2
      have b1 := (c.p.ram 0x71A).toNat_lt; have b2 := (c.p.ram 0x71B).toNat_lt; have b3 := (c.p.ram 0x71C).toNat_lt; have b4 := (c.p.ram 0x71D).toNat_lt
      have hs' := UInt8.lt_iff_toNat_lt.1 hs
      simp only [show (0x40 : UInt8).toNat = 64 from rfl] at hs'
      have kd : c.p.ram k.kind = 6 := by simpa [VS.mem] using g (k.kind, .set [6]) (by simp [rowOn])
      obtain ⟨j, s, run, spc, sbad, o⟩ := right_reach 0xD6D5 (by intro z hz; revert hz; bv_decide) 0 c.p.regs.a c.p.regs.x c.p.regs.y c.p.regs.s c.p.regs.p c.p.ram c.p.prg c.p.cyc
        (codeAt_rom T.here.code cull_codes.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom T.here.code cull_codes.2 (Nat.le_of_ble_eq_true rfl))
        (by simpa using T.here.i) (by rw [T.slot]; exact s5) (by rw [T.slot, a2]; exact kd) (by rw [T.here.sp]; decide) hs
        (UInt16.le_iff_toNat_le.2 (by simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, show (73 : UInt16).toNat = 73 from rfl, show (256 : UInt16).toNat = 256 from rfl]; omega))
        (UInt16.toNat_inj.1 (by simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, show (255 : UInt16).toNat = 255 from rfl, show (256 : UInt16).toNat = 256 from rfl]; omega))
      rw [Slice.runTo_at 0xD6D5 (j + 0) _ spc, ← T.here.bad, ← plain_eta' c.p T.here.pc rfl] at run
      refine ⟨s, run, spc, sbad, ?_⟩
      rw [T.slot, a1, a3] at o; exact o)
    refine (val.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' ⟨⟨t, ⟨l, hl, w⟩, e⟩, z⟩ => ⟨t, ⟨l, row hl, w⟩, fun g' _ => ?_, e⟩
    have on := g' (k.on, .set [1]) (by simp [rowOn])
    have st := g' (k.state, .set [0, 4]) (by simp [rowOn])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at on st
    rcases z with z | z | z
    · rw [on] at z; exact absurd z (by decide)
    · unfold rightOkB at z
      rw [a4, a5] at z
      have b2 := (c'.p.ram 0x71B).toNat_lt; have b4 := (c'.p.ram 0x71D).toNat_lt; have b5 := (c'.p.ram k.page).toNat_lt; have b6 := (c'.p.ram k.pixel).toNat_lt
      simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, show (73 : UInt32).toNat = 73 from rfl, show (256 : UInt32).toNat = 256 from rfl] at z
      omega
    · rcases st with e | e <;> rw [e] at z <;> exact absurd z (by decide)
  · refine (go.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' ⟨t, ⟨l, hl, w⟩, e⟩ => ⟨t, ⟨l, row hl, w⟩, fun g' s => ?_, e⟩
    have sc : Screened c.p.ram := s.same fun a ha => (ed e a ha).symm
    have n : q ≠ rowOn k rowHeight := fun h => live ⟨h, sc⟩
    refine absurd g' (out (l := l) ?_ w)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hq
    rcases hl with rfl | rfl
    · exact hq.resolve_left n
    · exact .inr rfl

#print axioms cull_run
end Smb.Level.Surface.Lanes

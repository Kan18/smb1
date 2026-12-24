import Smb.Sim.Leaf.Ok

/-!
# `Ok`'s clauses read only their cells (generated; do not edit)

For each clause whose reads are static (`dyn_NAME = false`), `c_NAME_congr`: two RAMs that agree on `cells_NAME`
give the clause the same value. 61 theorems. The proof is the same script for every clause: unfold the clause, its
`d_` definitions and keys, expand the literal ranges, and rewrite every `rd r e` to `rd r' e` by `rd_congr`, whose
side condition (the address `e & $7FF` is in `cells_NAME`) is closed by `decide`. So each theorem also checks
`gen_ok.py`'s read set of that clause against the Lean term: a read outside `cells_NAME` leaves an `rd r` that the
final `rfl` cannot close.

Dynamic clauses: `sound`, `shuffle` (literal RAM reads once the builtin is unfolded; the same script); `uploadBound`,
`buffers`, `bufAll`, `buf2len` (the upload parse, `upParse_congr`: static on `$0300–$05FF`, which `cells_NAME`
contains); `apT` (table columns, `Tab.has_congr`). No theorem: `titleWalk`, `demoT`.
-/
namespace Smb.Sim.Leaf.Ok

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem rd_congr {r r' : Ram} {L : List UInt16} (h : ∀ a ∈ L, r a = r' a) {e : Int}
    (he : L.contains (UInt16.ofNat (u32 e % 0x800)) = true) : rd r e = rd r' e := by
  unfold rd; rw [h _ (List.contains_iff_mem.mp he)]

theorem allR_congr {lo hi : Int} {f g : Int → Bool} (h : ∀ j ∈ List.range (hi - lo).toNat, f (lo + j) = g (lo + j)) :
    allR lo hi f = allR lo hi g := by
  unfold allR
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun H j hj => (h j hj) ▸ H j hj, fun H j hj => (h j hj).symm ▸ H j hj⟩

/-- A long range over the RAM (`allR lo hi (fun a => … rd c a …)`): every address of the range is in the list. -/
def rangeIn (L : List UInt16) (lo hi : Int) : Bool :=
  (List.range (hi - lo).toNat).all fun j => L.contains (UInt16.ofNat (u32 (lo + j) % 0x800))

theorem rangeIn_mem {L : List UInt16} {lo hi : Int} (hc : rangeIn L lo hi = true) {j : Nat}
    (hj : j ∈ List.range (hi - lo).toNat) : L.contains (UInt16.ofNat (u32 (lo + j) % 0x800)) = true :=
  List.all_eq_true.mp hc j hj

/-! ### The upload parse reads RAM only in `$0300–$05FF`

`upParse` reads the record header at `p` after checking `upWin p`, and the control byte at `p + 2` before checking
`p + 2`; when `p + 2` is outside the window the record is rejected whatever that byte is (`size ≥ 3`). So two RAMs
that agree on the window give the same parse. -/

theorem band3F_nonneg (x : Int) : 0 ≤ band x 0x3F ∧ band x 0x3F ≤ 0x3F := by
  unfold band s32
  have h1 : u32 x &&& u32 0x3F ≤ u32 0x3F := Nat.and_le_right
  have h2 : u32 0x3F = 63 := by decide
  rw [h2] at h1 ⊢
  split <;> omega

theorem upParse_congr {r r' : Ram} (hW : ∀ a : Int, upWin a = true → upRd r a = upRd r' a) :
    ∀ f p x s, upParse r f p x s = upParse r' f p x s := by
  intro f
  induction f with
  | zero => intro p x s; rfl
  | succ f ih =>
    intro p x s
    simp only [upParse]
    by_cases hw : upWin p = true
    · rw [hW p hw]
      by_cases hw2 : upWin (p + 2) = true
      · rw [hW (p + 2) hw2, ih]
      · have key : ∀ ctl : Int, band ctl 0x3F ≠ 0 →
            (List.range (3 + (if band ctl 0x40 != 0 then 1 else band ctl 0x3F)).toNat).all (fun i => upWin (p + i)) = false := by
          intro ctl hl
          rw [List.all_eq_false]
          refine ⟨2, List.mem_range.mpr ?_, by simpa using hw2⟩
          have := band3F_nonneg ctl
          split <;> omega
        generalize upRd r (p + 2) = c1
        generalize upRd r' (p + 2) = c2
        by_cases h1 : band c1 0x3F = 0 <;> by_cases h2 : band c2 0x3F = 0
        · simp [h1, h2]
        · rw [key c2 h2]; simp [h1, h2]
        · rw [key c1 h1]; simp [h1, h2]
        · rw [key c1 h1, key c2 h2]; simp [h1, h2]
    · simp [hw]


/-- The window `$0300–$05FF` is in the list. -/
def winIn (L : List UInt16) : Bool := (List.range 0x300).all fun j => L.contains (UInt16.ofNat (0x300 + j))

theorem upRd_win {r r' : Ram} {L : List UInt16} (h : ∀ a ∈ L, r a = r' a) (hL : winIn L = true) :
    ∀ a : Int, upWin a = true → upRd r a = upRd r' a := by
  intro a hw
  unfold upRd
  simp only
  split
  · rfl
  · rename_i hge
    unfold upWin at hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hw
    have hn : (u32 a % 65536 : Nat) < 0x2000 ∧ 0x300 ≤ (u32 a % 65536 : Nat) % 0x800 ∧
        (u32 a % 65536 : Nat) % 0x800 ≤ 0x5FF := by omega
    unfold rd
    have hu : u32 ((u32 a % 65536 : Nat) : Int) = u32 a % 65536 := by
      unfold u32; omega
    rw [hu]
    have hj := List.all_eq_true.mp hL ((u32 a % 65536) % 0x800 - 0x300)
      (List.mem_range.mpr (by omega))
    have he : 0x300 + ((u32 a % 65536) % 0x800 - 0x300) = (u32 a % 65536) % 0x800 := by omega
    rw [he] at hj
    rw [h _ (List.contains_iff_mem.mp hj)]

theorem b_upload_parse_congr {r r' : Ram} (hW : ∀ a : Int, upWin a = true → upRd r a = upRd r' a) (p : Int) :
    b_upload_parse r p = b_upload_parse r' p := by
  unfold b_upload_parse; rw [upParse_congr hW]

theorem b_upload_end_congr {r r' : Ram} (hW : ∀ a : Int, upWin a = true → upRd r a = upRd r' a) (p : Int) :
    b_upload_end r p = b_upload_end r' p := by
  unfold b_upload_end; rw [upParse_congr hW]

/-! ### Table membership reads the table's columns -/

/-- The table's columns are in the list. -/
def colsIn (L : List UInt16) (t : Tab) : Bool := (List.range t.cols.size).all fun j => L.contains t.cols[j]!

theorem Tab.has_congr {t : Tab} {r r' : Ram} {L : List UInt16} (h : ∀ a ∈ L, r a = r' a)
    (hc : colsIn L t = true) : t.has r = t.has r' := by
  unfold Tab.has
  congr 1
  funext row
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have e : ∀ j ∈ List.range t.cols.size, r t.cols[j]! = r' t.cols[j]! := fun j hj =>
    h _ (List.contains_iff_mem.mp (List.all_eq_true.mp hc j hj))
  exact ⟨fun H j hj => e j hj ▸ H j hj, fun H j hj => (e j hj).symm ▸ H j hj⟩

/-- `apT`'s table columns are in `cells_apT` (the table is decoded from hex, so this is computed). -/
theorem apT_cols : colsIn cells_apT tabT = true := by native_decide

theorem c_apT_congr {r r' : Ram} (h : ∀ a ∈ cells_apT, r a = r' a) : c_apT r = c_apT r' := by
  have hT := Tab.has_congr h apT_cols
  simp (disch := decide) only [c_apT, d_mo, d_tk, b_apt_ok, rd_congr h, hT] <;> rfl

theorem c_hwEntry_congr (e : EntryRegs) {r r' : Ram} (h : ∀ a ∈ cells_hwEntry, r a = r' a) :
    c_hwEntry e r = c_hwEntry e r' := by
  simp (disch := decide) only [c_hwEntry, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_cold_congr {r r' : Ram} (h : ∀ a ∈ cells_cold, r a = r' a) :
    c_cold r = c_cold r' := by
  simp (disch := decide) only [c_cold, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_modeTask_congr {r r' : Ram} (h : ∀ a ∈ cells_modeTask, r a = r' a) :
    c_modeTask r = c_modeTask r' := by
  simp (disch := decide) only [c_modeTask, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_mask779_congr {r r' : Ram} (h : ∀ a ∈ cells_mask779, r a = r' a) :
    c_mask779 r = c_mask779 r' := by
  simp (disch := decide) only [c_mask779, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_gameOver_congr {r r' : Ram} (h : ∀ a ∈ cells_gameOver, r a = r' a) :
    c_gameOver r = c_gameOver r' := by
  simp (disch := decide) only [c_gameOver, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_base_congr {r r' : Ram} (h : ∀ a ∈ cells_base, r a = r' a) :
    c_base r = c_base r' := by
  simp (disch := decide) only [c_base, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_active_congr {r r' : Ram} (h : ∀ a ∈ cells_active, r a = r' a) :
    c_active r = c_active r' := by
  simp (disch := decide) only [c_active, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_stream_congr {r r' : Ram} (h : ∀ a ∈ cells_stream, r a = r' a) :
    c_stream r = c_stream r' := by
  simp (disch := decide) only [c_stream, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_noAxe_range : rangeIn cells_noAxe 1280 1696 = true := by decide +kernel

theorem c_noAxe_congr {r r' : Ram} (h : ∀ a ∈ cells_noAxe, r a = r' a) :
    c_noAxe r = c_noAxe r' := by
  unfold c_noAxe; apply allR_congr; intro j hj; rw [rd_congr h (rangeIn_mem c_noAxe_range hj)]

theorem c_noCannon_congr {r r' : Ram} (h : ∀ a ∈ cells_noCannon, r a = r' a) :
    c_noCannon r = c_noCannon r' := by
  simp (disch := decide) only [c_noCannon, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_slots_congr {r r' : Ram} (h : ∀ a ∈ cells_slots, r a = r' a) :
    c_slots r = c_slots r' := by
  simp (disch := decide) only [c_slots, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_goombaSpeed_congr {r r' : Ram} (h : ∀ a ∈ cells_goombaSpeed, r a = r' a) :
    c_goombaSpeed r = c_goombaSpeed r' := by
  simp (disch := decide) only [c_goombaSpeed, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_areaPair_congr {r r' : Ram} (h : ∀ a ∈ cells_areaPair, r a = r' a) :
    c_areaPair r = c_areaPair r' := by
  simp (disch := decide) only [c_areaPair, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_sound_congr {r r' : Ram} (h : ∀ a ∈ cells_sound, r a = r' a) :
    c_sound r = c_sound r' := by
  simp (disch := decide) only [c_sound, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, b_sound_ok, rd_congr h] <;> rfl

theorem c_uploadSel_congr {r r' : Ram} (h : ∀ a ∈ cells_uploadSel, r a = r' a) :
    c_uploadSel r = c_uploadSel r' := by
  simp (disch := decide) only [c_uploadSel, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_uploadBound_win : winIn cells_uploadBound = true := by decide +kernel

theorem c_uploadBound_congr {r r' : Ram} (h : ∀ a ∈ cells_uploadBound, r a = r' a) :
    c_uploadBound r = c_uploadBound r' := by
  have hW := upRd_win h c_uploadBound_win
  simp (disch := decide) only [c_uploadBound, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h, b_upload_end_congr hW, b_upload_parse_congr hW] <;> rfl

theorem c_sprite0_congr {r r' : Ram} (h : ∀ a ∈ cells_sprite0, r a = r' a) :
    c_sprite0 r = c_sprite0 r' := by
  simp (disch := decide) only [c_sprite0, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_ctrl778_congr {r r' : Ram} (h : ∀ a ∈ cells_ctrl778, r a = r' a) :
    c_ctrl778 r = c_ctrl778 r' := by
  simp (disch := decide) only [c_ctrl778, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_hang_congr {r r' : Ram} (h : ∀ a ∈ cells_hang, r a = r' a) :
    c_hang r = c_hang r' := by
  simp (disch := decide) only [c_hang, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_split722_congr {r r' : Ram} (h : ∀ a ∈ cells_split722, r a = r' a) :
    c_split722 r = c_split722 r' := by
  simp (disch := decide) only [c_split722, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_scrollFx_congr {r r' : Ram} (h : ∀ a ∈ cells_scrollFx, r a = r' a) :
    c_scrollFx r = c_scrollFx r' := by
  simp (disch := decide) only [c_scrollFx, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_setup_congr {r r' : Ram} (h : ∀ a ∈ cells_setup, r a = r' a) :
    c_setup r = c_setup r' := by
  simp (disch := decide) only [c_setup, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_frenzy_congr {r r' : Ram} (h : ∀ a ∈ cells_frenzy, r a = r' a) :
    c_frenzy r = c_frenzy r' := by
  simp (disch := decide) only [c_frenzy, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_shuffle_congr {r r' : Ram} (h : ∀ a ∈ cells_shuffle, r a = r' a) :
    c_shuffle r = c_shuffle r' := by
  simp (disch := decide) only [c_shuffle, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, b_shuffle_ok, toI, rd_congr h] <;> rfl

theorem c_engine_congr {r r' : Ram} (h : ∀ a ∈ cells_engine, r a = r' a) :
    c_engine r = c_engine r' := by
  simp (disch := decide) only [c_engine, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_parser_congr {r r' : Ram} (h : ∀ a ∈ cells_parser, r a = r' a) :
    c_parser r = c_parser r' := by
  simp (disch := decide) only [c_parser, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_areaPtrs_congr {r r' : Ram} (h : ∀ a ∈ cells_areaPtrs, r a = r' a) :
    c_areaPtrs r = c_areaPtrs r' := by
  simp (disch := decide) only [c_areaPtrs, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_taskScreen_congr {r r' : Ram} (h : ∀ a ∈ cells_taskScreen, r a = r' a) :
    c_taskScreen r = c_taskScreen r' := by
  simp (disch := decide) only [c_taskScreen, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_page_congr {r r' : Ram} (h : ∀ a ∈ cells_page, r a = r' a) :
    c_page r = c_page r' := by
  simp (disch := decide) only [c_page, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_zeros_congr {r r' : Ram} (h : ∀ a ∈ cells_zeros, r a = r' a) :
    c_zeros r = c_zeros r' := by
  simp (disch := decide) only [c_zeros, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_buffers_win : winIn cells_buffers = true := by decide +kernel

theorem c_buffers_congr {r r' : Ram} (h : ∀ a ∈ cells_buffers, r a = r' a) :
    c_buffers r = c_buffers r' := by
  have hW := upRd_win h c_buffers_win
  simp (disch := decide) only [c_buffers, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h, b_upload_end_congr hW, b_upload_parse_congr hW] <;> rfl

theorem c_player_congr {r r' : Ram} (h : ∀ a ∈ cells_player, r a = r' a) :
    c_player r = c_player r' := by
  simp (disch := decide) only [c_player, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_areaStyle_congr {r r' : Ram} (h : ∀ a ∈ cells_areaStyle, r a = r' a) :
    c_areaStyle r = c_areaStyle r' := by
  simp (disch := decide) only [c_areaStyle, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_titleBarrier_congr {r r' : Ram} (h : ∀ a ∈ cells_titleBarrier, r a = r' a) :
    c_titleBarrier r = c_titleBarrier r' := by
  simp (disch := decide) only [c_titleBarrier, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_uploadMode_congr {r r' : Ram} (h : ∀ a ∈ cells_uploadMode, r a = r' a) :
    c_uploadMode r = c_uploadMode r' := by
  simp (disch := decide) only [c_uploadMode, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_speeds_congr {r r' : Ram} (h : ∀ a ∈ cells_speeds, r a = r' a) :
    c_speeds r = c_speeds r' := by
  simp (disch := decide) only [c_speeds, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_fallRel_congr {r r' : Ram} (h : ∀ a ∈ cells_fallRel, r a = r' a) :
    c_fallRel r = c_fallRel r' := by
  simp (disch := decide) only [c_fallRel, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_areaCursor_congr {r r' : Ram} (h : ∀ a ∈ cells_areaCursor, r a = r' a) :
    c_areaCursor r = c_areaCursor r' := by
  simp (disch := decide) only [c_areaCursor, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_hardMode_congr {r r' : Ram} (h : ∀ a ∈ cells_hardMode, r a = r' a) :
    c_hardMode r = c_hardMode r' := by
  simp (disch := decide) only [c_hardMode, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_soundBytes_congr {r r' : Ram} (h : ∀ a ∈ cells_soundBytes, r a = r' a) :
    c_soundBytes r = c_soundBytes r' := by
  simp (disch := decide) only [c_soundBytes, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_a5ntHi_congr {r r' : Ram} (h : ∀ a ∈ cells_a5ntHi, r a = r' a) :
    c_a5ntHi r = c_a5ntHi r' := by
  simp (disch := decide) only [c_a5ntHi, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_a5ntLo_congr {r r' : Ram} (h : ∀ a ∈ cells_a5ntLo, r a = r' a) :
    c_a5ntLo r = c_a5ntLo r' := by
  simp (disch := decide) only [c_a5ntLo, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_a5col_congr {r r' : Ram} (h : ∀ a ∈ cells_a5col, r a = r' a) :
    c_a5col r = c_a5col r' := by
  simp (disch := decide) only [c_a5col, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_a5colRel_congr {r r' : Ram} (h : ∀ a ∈ cells_a5colRel, r a = r' a) :
    c_a5colRel r = c_a5colRel r' := by
  simp (disch := decide) only [c_a5colRel, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_bufAll_win : winIn cells_bufAll = true := by decide +kernel

theorem c_bufAll_congr {r r' : Ram} (h : ∀ a ∈ cells_bufAll, r a = r' a) :
    c_bufAll r = c_bufAll r' := by
  have hW := upRd_win h c_bufAll_win
  simp (disch := decide) only [c_bufAll, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h, b_upload_end_congr hW, b_upload_parse_congr hW] <;> rfl

theorem c_digits_congr {r r' : Ram} (h : ∀ a ∈ cells_digits, r a = r' a) :
    c_digits r = c_digits r' := by
  simp (disch := decide) only [c_digits, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_timeUp_congr {r r' : Ram} (h : ∀ a ∈ cells_timeUp, r a = r' a) :
    c_timeUp r = c_timeUp r' := by
  simp (disch := decide) only [c_timeUp, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_demoEng_congr {r r' : Ram} (h : ∀ a ∈ cells_demoEng, r a = r' a) :
    c_demoEng r = c_demoEng r' := by
  simp (disch := decide) only [c_demoEng, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_titleCopyAt_congr {r r' : Ram} (h : ∀ a ∈ cells_titleCopyAt, r a = r' a) :
    c_titleCopyAt r = c_titleCopyAt r' := by
  simp (disch := decide) only [c_titleCopyAt, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_halfway_congr {r r' : Ram} (h : ∀ a ∈ cells_halfway, r a = r' a) :
    c_halfway r = c_halfway r' := by
  simp (disch := decide) only [c_halfway, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_lives_congr {r r' : Ram} (h : ∀ a ∈ cells_lives, r a = r' a) :
    c_lives r = c_lives r' := by
  simp (disch := decide) only [c_lives, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_hidden1up_congr {r r' : Ram} (h : ∀ a ∈ cells_hidden1up, r a = r' a) :
    c_hidden1up r = c_hidden1up r' := by
  simp (disch := decide) only [c_hidden1up, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_gameOver0_congr {r r' : Ram} (h : ∀ a ∈ cells_gameOver0, r a = r' a) :
    c_gameOver0 r = c_gameOver0 r' := by
  simp (disch := decide) only [c_gameOver0, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_fallCap_congr {r r' : Ram} (h : ∀ a ∈ cells_fallCap, r a = r' a) :
    c_fallCap r = c_fallCap r' := by
  simp (disch := decide) only [c_fallCap, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_screenParse_congr {r r' : Ram} (h : ∀ a ∈ cells_screenParse, r a = r' a) :
    c_screenParse r = c_screenParse r' := by
  simp (disch := decide) only [c_screenParse, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_titleIdle_congr {r r' : Ram} (h : ∀ a ∈ cells_titleIdle, r a = r' a) :
    c_titleIdle r = c_titleIdle r' := by
  simp (disch := decide) only [c_titleIdle, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_bonusPage_congr {r r' : Ram} (h : ∀ a ∈ cells_bonusPage, r a = r' a) :
    c_bonusPage r = c_bonusPage r' := by
  simp (disch := decide) only [c_bonusPage, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_pageMax_congr {r r' : Ram} (h : ∀ a ∈ cells_pageMax, r a = r' a) :
    c_pageMax r = c_pageMax r' := by
  simp (disch := decide) only [c_pageMax, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_metatiles_range : rangeIn cells_metatiles 1280 1696 = true := by decide +kernel

theorem c_metatiles_congr {r r' : Ram} (h : ∀ a ∈ cells_metatiles, r a = r' a) :
    c_metatiles r = c_metatiles r' := by
  unfold c_metatiles; apply allR_congr; intro j hj; rw [rd_congr h (rangeIn_mem c_metatiles_range hj)]

theorem c_forces_congr {r r' : Ram} (h : ∀ a ∈ cells_forces, r a = r' a) :
    c_forces r = c_forces r' := by
  simp (disch := decide) only [c_forces, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h] <;> rfl

theorem c_buf2len_win : winIn cells_buf2len = true := by decide +kernel

theorem c_buf2len_congr {r r' : Ram} (h : ∀ a ∈ cells_buf2len, r a = r' a) :
    c_buf2len r = c_buf2len r' := by
  have hW := upRd_win h c_buf2len_win
  simp (disch := decide) only [c_buf2len, d_mo, d_tk, d_play, d_demo, d_setupT, d_area, d_titleCopy, d_selPtr, d_parsed, allR, anyR, List.range, List.range.loop, List.all_cons, List.all_nil, List.any_cons, List.any_nil, kPTRS, kHALFWAY, kDATAIDS, kAREA, kAREADATA, kSTARTAREA, kPAGEMAX, kCURSOR, kSTREAM3, ptrsE, lev, Int.reduceSub, Int.reduceToNat, rd_congr h, b_upload_end_congr hW, b_upload_parse_congr hW] <;> rfl

end Smb.Sim.Leaf.Ok

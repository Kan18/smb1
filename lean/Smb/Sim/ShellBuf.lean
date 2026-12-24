import Smb.Sim.Reader.Stage
import Smb.Sim.LeafLift

/-!
# The VRAM buffers through the handler's shell: generic facts

* `bufOut L ex`: the leaf `L` writes nothing in `$0300`-`$0743` (where both buffers' chains lie) except the cells
  `ex`, stack area included (a Boolean check on the footprint, for `native_decide`).
* `committed_of_frame`: a leaf with `bufOut L []` keeps `Committed`.
* `committed_clear1_of` / `committed_clear2_of`: the shell's clear (`sh3a`/`sh3b`), with `LeafKeeps2`'s frame
  clause (which says nothing at or above `$0800`), through `committed_clear1`/`committed_clear2`.
* `run_split`: a run from `Stage I` from one from `Stage (I ∧ J)` and one from `Stage (I ∧ K)`, when `I → J ∨ K`
  (the selector `$0773 ∈ {0, 6}` splits `sh2` and `sh3`).
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Committed Smb.Sim.Reader

/-- `L` writes nothing in `$0300`-`$0743` except the cells `ex`. -/
def bufOut (L : Spec) (ex : List UInt16) : Bool :=
  (List.range 0x444).all fun i => let a := (0x300 + i).toUInt16
    ex.contains a || (!L.F a && !stackB L.s (L.depth + 2) a)

/-- The frame clause on `$0300`-`$0743`, outside `ex`. -/
theorem frame_buf {L : Spec} {ex : List UInt16} (hb : bufOut L ex = true) {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a)
    (a : UInt16) (h1 : 0x300 ≤ a) (h2 : a ≤ 0x743) (hx : ex.contains a = false) : y a = x a := by
  have n1 := UInt16.le_iff_toNat_le.mp h1
  have n2 := UInt16.le_iff_toNat_le.mp h2
  simp at n1 n2
  have e := List.all_eq_true.mp hb (a.toNat - 0x300) (List.mem_range.mpr (by omega))
  have ea : (0x300 + (a.toNat - 0x300)).toUInt16 = a := by
    rw [show 0x300 + (a.toNat - 0x300) = a.toNat by omega]; exact UInt16.ofNat_toNat
  simp only [ea, hx, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at e
  refine hfr a (UInt16.lt_iff_toNat_lt.mpr (by simp; omega)) e.1 ?_
  intro hs; rw [(stackB_iff _ _ _).mpr hs] at e; cases e.2

/-- A leaf that writes nothing in `$0300`-`$0743` keeps `Committed`. -/
theorem committed_of_frame {L : Spec} (hb : bufOut L [] = true) {lim1 lim2 : Nat} (hl1 : lim1 ≤ 0x400)
    (hl2 : lim2 ≤ 0x400) {x y : Ram} (hx : Committed lim1 lim2 x)
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) :
    Committed lim1 lim2 y :=
  have h := fun a h1 h2 => frame_buf hb hfr a h1 h2 rfl
  ⟨buf1_keep hl1 h hx.1, buf2_keep hl2 h hx.2⟩

/-- The RAM that is `y` on `$0300`-`$0743` and `x` elsewhere. -/
def mixBuf (x y : Ram) (a : UInt16) : UInt8 := if 0x300 ≤ a ∧ a ≤ 0x743 then y a else x a

theorem mixBuf_in {x y : Ram} {a : UInt16} (h1 : 0x300 ≤ a) (h2 : a ≤ 0x743) : mixBuf x y a = y a := by
  simp [mixBuf, h1, h2]

theorem mixBuf_out {L : Spec} {ex : List UInt16} (hb : bufOut L ex = true) {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a)
    (a : UInt16) (hx : ex.contains a = false) : mixBuf x y a = x a := by
  unfold mixBuf; split
  · rename_i h; exact frame_buf hb hfr a h.1 h.2 hx
  · rfl

theorem committed_of_mix {lim1 lim2 : Nat} (hl1 : lim1 ≤ 0x400) (hl2 : lim2 ≤ 0x400) {x y : Ram}
    (h : Committed lim1 lim2 (mixBuf x y)) : Committed lim1 lim2 y :=
  have h' := fun a h1 h2 => (mixBuf_in (x := x) (y := y) h1 h2).symm
  ⟨buf1_keep hl1 h' h.1, buf2_keep hl2 h' h.2⟩

/-- **The clear of buffer 1** (`sh3a`) keeps `Committed`. -/
theorem committed_clear1_of {L : Spec} (hb : bufOut L [0x300, 0x301, 0x773] = true) {lim1 lim2 : Nat}
    (hl1 : lim1 ≤ 0x400) (hl2 : lim2 ≤ 0x400) {x y : Ram} (hx : Committed lim1 lim2 x)
    (e0 : y 0x300 = 0) (e1 : y 0x301 = 0)
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) :
    Committed lim1 lim2 y := by
  refine committed_of_mix hl1 hl2 (committed_clear1 hx hl2 ?_ ?_ fun a n0 n1 n3 => mixBuf_out hb hfr a ?_)
  · rw [mixBuf_in (by decide) (by decide)]; exact e0
  · rw [mixBuf_in (by decide) (by decide)]; exact e1
  · simp [n0, n1, n3]

/-- **The clear of buffer 2** (`sh3b`) keeps `Committed`; needs `lim1 ≤ $3E`. -/
theorem committed_clear2_of {L : Spec} (hb : bufOut L [0x340, 0x341, 0x773] = true) {lim1 lim2 : Nat}
    (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x400) {x y : Ram} (hx : Committed lim1 lim2 x)
    (e0 : y 0x340 = 0) (e1 : y 0x341 = 0)
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) :
    Committed lim1 lim2 y := by
  refine committed_of_mix (by omega) hl2 (committed_clear2 hx hl1 ?_ ?_ fun a n0 n1 n3 => mixBuf_out hb hfr a ?_)
  · rw [mixBuf_in (by decide) (by decide)]; exact e0
  · rw [mixBuf_in (by decide) (by decide)]; exact e1
  · simp [n0, n1, n3]

/-- **Case split of a run on its entry state.** -/
theorem run_split {I J K : Ram → Prop} {r : Ram} {pc : UInt16} {s : UInt8} {V : List UInt16} {b : UInt16}
    {Q : Plan.Core → Prop} (hs : ∀ x, I x → J x ∨ K x)
    (h1 : Run (Stage (fun x => I x ∧ J x) r pc s) V b Q) (h2 : Run (Stage (fun x => I x ∧ K x) r pc s) V b Q) :
    Run (Stage I r pc s) V b Q := by
  intro δ _ t hp
  rcases hs _ hp.inv with h | h
  · exact h1 δ t ⟨hp.here, hp.agree, ⟨hp.inv, h⟩, hp.frm⟩
  · exact h2 δ t ⟨hp.here, hp.agree, ⟨hp.inv, h⟩, hp.frm⟩

end Smb.Sim

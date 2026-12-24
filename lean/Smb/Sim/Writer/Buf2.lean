import Smb.Sim.Reader.Append

/-!
# Buffer 2: writing at its offset keeps `Committed`

Buffer 2 is written by W2 (`RenderAreaGraphics`, one 29-byte column record) and W3 (`RenderAttributeTables`, seven
4-byte records), each at offset `v = $0340`, ending with `$0340 := v + size` and a terminator there. Its offset is
also set to 0 (`$AF8C`, before the area parser; the NMI's clear `$80D5`, which also zeroes `$0341`). `Buf2` allows
`$0340 ∈ {0, n}` for the chain end `n`, so:

* `committed_reset2`: `$0340 := 0` with nothing else in either window changed keeps `Committed` (the stale chain
  stays, `$0340 = 0`).
* `committed_write2`: a chain written from `v = $0340` to `m ≤ lim2`, `$0340 := m`, bytes before `v` and buffer 1's
  window unchanged, keeps `Committed`. If `v = 0` the new chain replaces the stale one; if `v = n` it extends it
  (`chain_trans`). Writers supply the chain from `v` (`w3_chain`).
* `buf1_keep_lo`: buffer 1 (`lim1 ≤ $3E`) reads only `$0300`-`$033F`.
-/
namespace Smb.Sim.Reader
open Smb.Committed

/-- A chain from `i` to `v` in `x`, unchanged in `y`, followed by a chain from `v` to `m` in `y`. -/
theorem chain_trans {x y : Ram} {b : UInt16} {i v m : Nat} (h1 : Chain x b i v)
    (hfr : ∀ j, i ≤ j → j < v → y (b + j.toUInt16) = x (b + j.toUInt16)) (h2 : Chain y b v m) : Chain y b i m := by
  induction h1 with
  | stop _ => exact h2
  | @cons i n hz hc rest ih =>
    have hle := chain_le rest
    have h3 := recSize_ge (x (b + i.toUInt16 + 2))
    have e0 : y (b + i.toUInt16) = x (b + i.toUInt16) := hfr i (Nat.le_refl _) (by omega)
    have e2 : y (b + i.toUInt16 + 2) = x (b + i.toUInt16 + 2) := by
      have := hfr (i + 2) (by omega) (by omega)
      rw [toU16_add, ← UInt16.add_assoc] at this; exact this
    refine .cons (by rw [e0]; exact hz) (by rw [e2]; exact hc) ?_
    rw [e2]
    exact ih (fun j h1 h2 => hfr j (by omega) h2) h2

/-- Buffer 1 with `lim1 ≤ $3E` reads only `$0300`-`$033F`. -/
theorem buf1_keep_lo {lim1 : Nat} {x y : Ram} (hl : lim1 ≤ 0x3E)
    (h : ∀ a : UInt16, 0x300 ≤ a.toNat → a.toNat ≤ 0x33F → y a = x a) (hx : Buf1 lim1 x) : Buf1 lim1 y := by
  obtain ⟨ch, hle⟩ := hx
  have e : y 0x300 = x 0x300 := h _ (by decide) (by decide)
  rw [Buf1, e]
  refine ⟨chain_congr ch (fun j _ hj => ?_), hle⟩
  have hn : ((0x301 : UInt16) + j.toUInt16).toNat = 0x301 + j := by simp [UInt16.toNat_add]; omega
  exact h _ (by rw [hn]; omega) (by rw [hn]; omega)

/-- **`$0340 := 0`** (`$AF8C`; the NMI's clear, which also zeroes `$0341`, is `committed_write2` with the empty
chain or this lemma): the chain stays, the offset is 0. -/
theorem committed_reset2 {lim1 lim2 : Nat} {x y : Ram} (hx : Committed lim1 lim2 x) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x400)
    (h0 : y 0x340 = 0) (h : ∀ a : UInt16, a ≠ 0x340 → 0x300 ≤ a.toNat → a.toNat ≤ 0x743 → y a = x a) :
    Committed lim1 lim2 y := by
  refine ⟨buf1_keep_lo hl1 (fun a h1 h2 => h a (fun e => by subst e; simp at h2) h1 (by omega)) hx.1, ?_⟩
  obtain ⟨n, ch, hle, -⟩ := hx.2
  refine ⟨n, chain_congr ch (fun j _ hj => ?_), hle, Or.inl (by rw [h0]; rfl)⟩
  have hn : ((0x341 : UInt16) + j.toUInt16).toNat = 0x341 + j := by simp [UInt16.toNat_add]; omega
  exact h _ (fun e => by rw [e] at hn; simp at hn; omega) (by rw [hn]; omega) (by rw [hn]; omega)

/-- **A chain written at buffer 2's offset.** `v = $0340` is 0 or the old chain end (`Buf2`); the new chain runs
from `v` to `m ≤ lim2` and `$0340 := m`. -/
theorem committed_write2 {lim1 lim2 : Nat} {x y : Ram} (hx : Committed lim1 lim2 x) (hl1 : lim1 ≤ 0x3E) {m : Nat}
    (hch : Chain y 0x341 (x 0x340).toNat m) (hoff : (y 0x340).toNat = m) (hlim : m ≤ lim2)
    (hfr2 : ∀ j, j < (x 0x340).toNat → y (0x341 + j.toUInt16) = x (0x341 + j.toUInt16))
    (hfr1 : ∀ a : UInt16, 0x300 ≤ a.toNat → a.toNat ≤ 0x33F → y a = x a) : Committed lim1 lim2 y := by
  refine ⟨buf1_keep_lo hl1 hfr1 hx.1, ?_⟩
  obtain ⟨n, ch, -, h40⟩ := hx.2
  rcases h40 with e | e
  · rw [e] at hch; exact ⟨m, hch, hlim, Or.inr hoff⟩
  · rw [e] at hch hfr2
    exact ⟨m, chain_trans ch (fun j _ hj => hfr2 j hj) hch, hlim, Or.inr hoff⟩

end Smb.Sim.Reader

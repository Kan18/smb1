import Smb.Sim.Reader.Call

/-!
# Appending one record to buffer 1 keeps `Committed`

`chain_extend`: a chain ending at `o`, with the bytes before `o` unchanged, a record at `o` (header byte `≠ 0`,
`ctl &&& $3F ≠ 0`) and a zero byte at `o + recSize ctl`, is a chain ending at `o + recSize ctl`.

`committed_append1`: buffer 1 committed, a record written at its offset `o = $0300` with its terminator, `$0300`
moved to the new end `o + recSize ctl ≤ lim1 ≤ $3E`, nothing before `o` changed and nothing from `$0340` on
changed: both buffers are committed. `lim1 ≤ $3E` keeps the record and its terminator below `$0340`
(`$0301 + $3E = $033F`). This is the writer-independent part of every buffer-1 append (W4, W5, W6, W7).
-/
namespace Smb.Sim.Reader
open Smb.Committed

theorem chain_extend {x y : Ram} {b : UInt16} {i o : Nat} (h : Chain x b i o)
    (hfr : ∀ j, i ≤ j → j < o → y (b + j.toUInt16) = x (b + j.toUInt16))
    (h0 : y (b + o.toUInt16) ≠ 0) (hl : y (b + o.toUInt16 + 2) &&& 0x3F ≠ 0)
    (ht : y (b + (o + recSize (y (b + o.toUInt16 + 2))).toUInt16) = 0) :
    Chain y b i (o + recSize (y (b + o.toUInt16 + 2))) := by
  induction h with
  | stop _ => exact .cons h0 hl (.stop ht)
  | @cons i n hz hc rest ih =>
    have hle := chain_le rest
    have h3 := recSize_ge (x (b + i.toUInt16 + 2))
    have e0 : y (b + i.toUInt16) = x (b + i.toUInt16) := hfr i (Nat.le_refl _) (by omega)
    have e2 : y (b + i.toUInt16 + 2) = x (b + i.toUInt16 + 2) := by
      have := hfr (i + 2) (by omega) (by omega)
      rw [toU16_add, ← UInt16.add_assoc] at this; exact this
    refine .cons (by rw [e0]; exact hz) (by rw [e2]; exact hc) ?_
    rw [e2]
    exact ih (fun j h1 h2 => hfr j (by omega) h2) h0 hl ht

/-- Buffer 2 reads only `$0340`-`$0743`. -/
theorem buf2_keep' {lim2 : Nat} {x y : Ram} (hl : lim2 ≤ 0x400) (h : ∀ a : UInt16, 0x340 ≤ a → a ≤ 0x743 → y a = x a)
    (hx : Buf2 lim2 x) : Buf2 lim2 y := by
  obtain ⟨n, ch, hle, h40⟩ := hx
  have e : y 0x340 = x 0x340 := h _ (by decide) (by decide)
  refine ⟨n, chain_congr ch (fun j _ hj => ?_), hle, by rw [e]; exact h40⟩
  have hju : j.toUInt16 ≤ 0x402 := by rw [UInt16.le_iff_toNat_le]; simp; omega
  apply h
  · revert hju; generalize j.toUInt16 = u; intro hju; bv_decide
  · revert hju; generalize j.toUInt16 = u; intro hju; bv_decide

/-- **Appending one record to buffer 1.** -/
theorem committed_append1 {lim1 lim2 : Nat} {x y : Ram} (hx : Committed lim1 lim2 x) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x400)
    (h0 : y (0x301 + (x 0x300).toNat.toUInt16) ≠ 0)
    (hl : y (0x301 + (x 0x300).toNat.toUInt16 + 2) &&& 0x3F ≠ 0)
    (ht : y (0x301 + ((x 0x300).toNat + recSize (y (0x301 + (x 0x300).toNat.toUInt16 + 2))).toUInt16) = 0)
    (hoff : (y 0x300).toNat = (x 0x300).toNat + recSize (y (0x301 + (x 0x300).toNat.toUInt16 + 2)))
    (hlim : (y 0x300).toNat ≤ lim1)
    (hfr1 : ∀ j, j < (x 0x300).toNat → y (0x301 + j.toUInt16) = x (0x301 + j.toUInt16))
    (hfr2 : ∀ a : UInt16, 0x340 ≤ a → a ≤ 0x743 → y a = x a) : Committed lim1 lim2 y := by
  obtain ⟨⟨ch, -⟩, b2⟩ := hx
  refine ⟨⟨?_, hlim⟩, buf2_keep' hl2 hfr2 b2⟩
  rw [hoff]
  exact chain_extend ch (fun j _ hj => hfr1 j hj) h0 hl ht

end Smb.Sim.Reader

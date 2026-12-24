/-!
# `Committed`: the VRAM buffers hold a well-formed record chain

The predicate UpdateScreen (`$8EDD`) needs on entry, stated over RAM as `UInt16 → UInt8` and importing only core,
so both cert and rom can import it.

A record at offset `i` of a buffer based at `b` is `hi lo ctl payload`: `hi = m (b+i) ≠ 0`, the length
`ctl &&& $3F ≠ 0`, and the payload is one byte if `ctl` bit 6 (repeat) is set, else `len` bytes. A chain ends at
the first zero header byte.

* Buffer 1 (`$301`, offset `$300`): the chain from `$301` ends exactly at offset `m $300`, and `m $300 ≤ lim1`.
* Buffer 2 (`$341`, offset `$340`): the chain from `$341` ends at some `n ≤ lim2`, and `m $340 ∈ {0, n}`.
  `$340 = 0` with `n > 0` is a real state: `$8A4D` (axe, coin above a bumped block) writes a block record at
  the fixed `$341` without moving `$340`.

The limits are parameters: 1-1 needs `lim1 = 52, lim2 = 33` (fuzz maxima 42 / 29); later levels need more
(67 is the planned figure), so no constant is fixed here and none belongs in Ok or Game.
-/

namespace Smb.Committed

/-- Bytes a record with control byte `ctl` occupies, header included. -/
def recSize (ctl : UInt8) : Nat := 3 + (if ctl &&& 0x40 ≠ 0 then 1 else (ctl &&& 0x3F).toNat)

/-- `Chain m b i n`: from offset `i` of the buffer at `b`, records follow one another and the chain's zero
terminator is at offset `n`. -/
inductive Chain (m : UInt16 → UInt8) (b : UInt16) : Nat → Nat → Prop
  | stop {i} : m (b + i.toUInt16) = 0 → Chain m b i i
  | cons {i n} : m (b + i.toUInt16) ≠ 0 → m (b + i.toUInt16 + 2) &&& 0x3F ≠ 0 →
      Chain m b (i + recSize (m (b + i.toUInt16 + 2))) n → Chain m b i n

/-- Buffer 1: chain from `$301` ends exactly at `$300`, within `lim1`. -/
def Buf1 (lim1 : Nat) (m : UInt16 → UInt8) : Prop :=
  Chain m 0x301 0 (m 0x300).toNat ∧ (m 0x300).toNat ≤ lim1

/-- Buffer 2: chain from `$341` ends at `n ≤ lim2`, and `$340` is `0` or `n`. -/
def Buf2 (lim2 : Nat) (m : UInt16 → UInt8) : Prop :=
  ∃ n, Chain m 0x341 0 n ∧ n ≤ lim2 ∧ ((m 0x340).toNat = 0 ∨ (m 0x340).toNat = n)

/-- Both buffers committed. The selector `$773 ∈ {0, 6}` is a separate clause (Ok / `E₀`); in play the reader
only ever sees buffer 1 (`$773 = 0`) or buffer 2 (`$773 = 6`); `$773 = 8` (ROM stream) comes only from
`AxeObj` `$9A09` (Bowser's palette), in castle levels only. -/
def Committed (lim1 lim2 : Nat) (m : UInt16 → UInt8) : Prop := Buf1 lim1 m ∧ Buf2 lim2 m

/-! ## A checker, for `decide`/`native_decide` on concrete states -/

/-- The chain end from offset `i`, giving up past offset `lim` or after `fuel` records. -/
def chainEnd (m : UInt16 → UInt8) (b : UInt16) (lim : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i > lim then none
    else if m (b + i.toUInt16) = 0 then some i
    else if m (b + i.toUInt16 + 2) &&& 0x3F = 0 then none
    else chainEnd m b lim fuel (i + recSize (m (b + i.toUInt16 + 2)))

theorem chain_of_chainEnd {m b lim} : ∀ fuel i n, chainEnd m b lim fuel i = some n → Chain m b i n
  | 0, _, _, h => by simp [chainEnd] at h
  | fuel + 1, i, n, h => by
    unfold chainEnd at h
    split at h
    · simp at h
    · split at h
      · cases h; exact .stop ‹_›
      · split at h
        · simp at h
        · exact .cons ‹_› ‹_› (chain_of_chainEnd fuel _ n h)

theorem chainEnd_le {m b lim} : ∀ fuel i n, chainEnd m b lim fuel i = some n → n ≤ lim
  | 0, _, _, h => by simp [chainEnd] at h
  | fuel + 1, i, n, h => by
    unfold chainEnd at h
    split at h
    · simp at h
    · split at h
      · cases h; omega
      · split at h
        · simp at h
        · exact chainEnd_le fuel _ n h

/-- Boolean form; a record is at least 4 bytes, so `lim / 4 + 1` records suffice (`fuel = lim + 1` is ample). -/
def committedB (lim1 lim2 : Nat) (m : UInt16 → UInt8) : Bool :=
  (chainEnd m 0x301 lim1 (lim1 + 1) 0 == some (m 0x300).toNat) &&
  (match chainEnd m 0x341 lim2 (lim2 + 1) 0 with
   | some n => (m 0x340).toNat == 0 || (m 0x340).toNat == n
   | none => false)

theorem committed_of_B {lim1 lim2 m} (h : committedB lim1 lim2 m = true) : Committed lim1 lim2 m := by
  unfold committedB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨chain_of_chainEnd _ _ _ h1, chainEnd_le _ _ _ h1⟩, ?_⟩
  split at h2
  · rename_i n e
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    exact ⟨n, chain_of_chainEnd _ _ _ e, chainEnd_le _ _ _ e, h2⟩
  · simp at h2

end Smb.Committed

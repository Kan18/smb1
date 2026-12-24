import Smb.Sim.OkInv
/-!
# `buf1`/`buf2` from `Ok`: the upload parser gives `Committed`'s chain

`parse_chain`: a successful run of `upParse` (the generated `Ok`'s buffer parser) from `B + i` (inside `$300`–`$5FF`)
ends at `B + n` with `Committed.Chain c B i n`. Then `ok_committed`: `OkRam ∧ inPlay` gives `Committed 52 33`.
-/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Smb.Sim.OkInv
open Smb.Sim.Leaf.Ok Smb.Sim Smb.Committed

theorem win_in_all : ((List.range 0x300).all fun j => upWin ((0x300 + j : Nat) : Int)) = true := by native_decide
theorem win_out_all : ((List.range 0x200).all fun j => !upWin ((0x600 + j : Nat) : Int)) = true := by native_decide
theorem band_all : ((List.range 0x800).all fun x => band (x : Int) 0xFFFF == (x : Int)) = true := by native_decide

theorem win_in {x : Nat} (h1 : 0x300 ≤ x) (h2 : x ≤ 0x5FF) : upWin (x : Int) = true := by
  have := List.all_eq_true.mp win_in_all (x - 0x300) (List.mem_range.mpr (by omega))
  rwa [show 0x300 + (x - 0x300) = x by omega] at this

theorem win_out {x : Nat} (h1 : 0x600 ≤ x) (h2 : x < 0x800) : upWin (x : Int) = false := by
  have := List.all_eq_true.mp win_out_all (x - 0x600) (List.mem_range.mpr (by omega))
  rw [show 0x600 + (x - 0x600) = x by omega] at this
  simpa using this

theorem band_id {x : Nat} (h : x < 0x800) : band (x : Int) 0xFFFF = (x : Int) := by
  have := List.all_eq_true.mp band_all x (List.mem_range.mpr h)
  simpa using this

theorem upRd_ram (c : Ram) {x : Nat} (h : x < 0x800) : upRd c (x : Int) = ((c (UInt16.ofNat x)).toNat : Int) := by
  have e1 : u32 (x : Int) % 65536 = x := by simp only [u32]; omega
  have e2 : u32 (x : Int) % 2048 = x := by simp only [u32]; omega
  simp only [upRd, e1, show ¬ (x ≥ 0x8000) by omega, ite_false, Smb.Sim.Leaf.Ok.rd, e2]

theorem addr (B i : Nat) : UInt16.ofNat B + i.toUInt16 = UInt16.ofNat (B + i) := by
  apply UInt16.toNat_inj.mp
  simp [UInt16.toNat_add, UInt16.toNat_ofNat, Nat.toUInt16]

theorem bctl (v : UInt8) : band ((v.toNat : Nat) : Int) 0x3F = (((v &&& 0x3F).toNat : Nat) : Int) ∧
    ((band ((v.toNat : Nat) : Int) 0x40 != 0) = true ↔ v &&& 0x40 ≠ 0) :=
  u8_all (P := fun v => band ((v.toNat : Nat) : Int) 0x3F = (((v &&& 0x3F).toNat : Nat) : Int) ∧
    ((band ((v.toNat : Nat) : Int) 0x40 != 0) = true ↔ v &&& 0x40 ≠ 0)) (by native_decide) v

theorem addr2 (x : Nat) : UInt16.ofNat x + 2 = UInt16.ofNat (x + 2) := by
  apply UInt16.toNat_inj.mp
  simp [UInt16.toNat_add, UInt16.toNat_ofNat]

/-- **The bridge**: a successful parse from `B + i` (window `$300`–`$5FF`) ends at `B + n` over a chain. -/
theorem parse_chain (c : Ram) (B : Nat) (hB : 0x300 ≤ B) :
    ∀ f (i : Nat) (r s : Int), 0 ≤ r → 0 ≤ s → B + i ≤ 0x600 →
      0 ≤ (upParse c f ((B + i : Nat) : Int) r s).1 →
      ∃ n, (upParse c f ((B + i : Nat) : Int) r s).2 = ((B + n : Nat) : Int) ∧ Chain c (UInt16.ofNat B) i n
  | 0, i, r, s, _, _, _, h => by simp [upParse] at h
  | f + 1, i, r, s, hr, hs, hi, h => by
    have hw : B + i ≤ 0x5FF := by
      rcases Nat.lt_or_ge (B + i) 0x600 with h' | h'
      · omega
      · have := win_out (x := B + i) (by omega) (by omega)
        unfold upParse at h
        simp only [this, Bool.not_false, ite_true] at h
        exact absurd h (by decide)
    have hwin := win_in (x := B + i) (by omega) hw
    have hrd := upRd_ram c (x := B + i) (by omega)
    have hp2 : ((B + i : Nat) : Int) + 2 = ((B + i + 2 : Nat) : Int) := by omega
    have hrd2 := upRd_ram c (x := B + i + 2) (by omega)
    generalize hv : c (UInt16.ofNat (B + i + 2)) = v at hrd2
    obtain ⟨hb1, hb2⟩ := bctl v
    unfold upParse at h ⊢
    simp only [hwin, Bool.not_true, Bool.false_eq_true, ite_false, hrd, hp2, hrd2, hb1] at h ⊢
    generalize hu : c (UInt16.ofNat (B + i)) = u at h ⊢
    by_cases h0 : u = 0
    · rw [h0] at h ⊢
      simp only [show ((((0 : UInt8).toNat : Nat) : Int) == 0) = true from rfl, ite_true]
      exact ⟨i, rfl, .stop (by rw [addr, hu, h0])⟩
    have hn : ((((u.toNat : Nat) : Int)) == 0) = false := by
      have : u.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
      simp; omega
    simp only [hn, Bool.false_eq_true, ite_false] at h ⊢
    by_cases hl : v &&& 63 = 0
    · rw [hl] at h
      simp only [show ((((0 : UInt8).toNat : Nat) : Int) == 0) = true from rfl, ite_true] at h
      exact absurd h (by decide)
    have hl' : ((((v &&& 63).toNat : Nat) : Int) == 0) = false := by
      have : (v &&& 63).toNat ≠ 0 := fun e => hl (UInt8.toNat_inj.mp e)
      rw [beq_eq_false_iff_ne]; exact_mod_cast this
    simp only [hl', Bool.false_eq_true, ite_false] at h ⊢
    have hsz : (3 + if (band ((v.toNat : Nat) : Int) 64 != 0) = true then 1 else (((v &&& 63).toNat : Nat) : Int)) =
        ((recSize v : Nat) : Int) := by
      unfold recSize
      by_cases h4 : v &&& 0x40 ≠ 0
      · rw [if_pos (hb2.mpr h4), if_pos h4]; omega
      · rw [if_neg (fun e => h4 (hb2.mp e)), if_neg h4]; omega
    rw [hsz] at h ⊢
    by_cases hall : ((List.range (((recSize v : Nat) : Int)).toNat).all fun j => upWin (((B + i : Nat) : Int) + (j : Int))) = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
      have hle : B + i + recSize v ≤ 0x600 := by
        refine Nat.le_of_not_lt fun hc => ?_
        have := List.all_eq_true.mp hall (0x600 - (B + i)) (by simp; omega)
        rw [show ((B + i : Nat) : Int) + ((0x600 - (B + i) : Nat) : Int) = ((0x600 : Nat) : Int) by omega,
          win_out (by omega) (by omega)] at this
        cases this
      rw [show ((B + i : Nat) : Int) + ((recSize v : Nat) : Int) = ((B + (i + recSize v) : Nat) : Int) by omega,
        band_id (by omega)] at h ⊢
      obtain ⟨n, he, hc⟩ := parse_chain c B hB f (i + recSize v) (r + 1) (s + (((v &&& 63).toNat : Nat) : Int))
        (by omega) (by omega) (by omega) h
      refine ⟨n, he, .cons ?_ ?_ ?_⟩
      · rw [addr, hu]; exact h0
      · rw [addr, addr2, hv]; exact hl
      · rw [addr, addr2, hv]; exact hc
    · simp only [Bool.not_eq_true] at hall
      simp only [hall, Bool.not_false, ite_true] at h
      exact absurd h (by decide)

/-- A nonnegative `upload_end` from `B` is `B + n` over a chain. -/
theorem end_chain (c : Ram) (B : Nat) (hB : 0x300 ≤ B) (hB2 : B ≤ 0x600) (h : 0 ≤ b_upload_end c (B : Int)) :
    ∃ n, b_upload_end c (B : Int) = ((B + n : Nat) : Int) ∧ Chain c (UInt16.ofNat B) 0 n := by
  unfold b_upload_end at h ⊢
  have p := parse_chain c B hB 256 0 0 0 (Int.le_refl _) (Int.le_refl _) (by omega)
  simp only [Nat.add_zero] at p
  dsimp only at h ⊢
  split at h
  · exact absurd h (by decide)
  · rename_i hneg
    rw [if_neg hneg]
    exact p (by omega)

theorem ok_clauses_buf {dp : DemoP} {c : Ram} (h : OkRam dp c) :
    c_buffers c = true ∧ c_bufAll c = true ∧ c_buf2len c = true := by
  simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp [h]

/-- **buf1 and buf2** (`InvP`'s `Committed 52 33`): clauses `buffers`, `bufAll`, `buf2len`, `base`, `uploadMode`,
in play. -/
theorem ok_committed {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : Committed 52 33 c := by
  obtain ⟨hbu, hba, hb2⟩ := ok_clauses_buf h
  have q := play_of hp
  have hsel := ok_sel h hp
  have hb := (okc h).1
  have htc : d_titleCopy c = false := by
    simp only [d_titleCopy, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
    rcases hsel with e | e <;> simp [show c (UInt16.ofNat 1907) = c 0x773 from rfl, e]
  have hmo : d_mo c = 1 := q.2.2
  simp only [c_buffers, q.1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbu
  simp only [c_bufAll, htc, hmo, Bool.not_false, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hba
  simp only [c_buf2len, q.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb2
  simp only [c_base, Bool.and_eq_true] at hb
  have h300 := hb.1.1.2
  have r768 : Smb.Sim.Leaf.Ok.rd c 768 = (((c 0x300).toNat : Nat) : Int) := by simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]; rfl
  have r832 : Smb.Sim.Leaf.Ok.rd c 832 = (((c 0x340).toNat : Nat) : Int) := by simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]; rfl
  rw [r768] at h300 hba hbu
  rw [r832] at hba hbu
  simp only [decide_eq_true_eq] at h300
  obtain ⟨⟨⟨g1, k1⟩, g2⟩, k2⟩ := hba
  obtain ⟨n1, e1, c1⟩ := end_chain c 769 (by decide) (by decide) (by simpa using g1)
  obtain ⟨n2, e2, c2⟩ := end_chain c 833 (by decide) (by decide) (by simpa using g2)
  have e1' : b_upload_end c 769 = 769 + (n1 : Int) := by simpa using e1
  have e2' : b_upload_end c 833 = 833 + (n2 : Int) := by simpa using e2
  have hn1 : n1 = (c 0x300).toNat := by
    rcases k1 with (z | ex) | ⟨⟨h10, -⟩, -⟩
    · have hm := hbu.1.1
      rw [z] at hm
      rw [e1'] at hm
      simp at hm
      omega
    · omega
    · exact absurd h10 (by decide)
  refine ⟨⟨hn1 ▸ c1, by omega⟩, n2, c2, by omega, by omega⟩

/-- **buf1** (`InvP`'s buffer-1 part), in play. -/
theorem ok_buf1 {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : Buf1 52 c := (ok_committed h hp).1

/-- **buf2** (`InvP`'s buffer-2 part), in play. -/
theorem ok_buf2 {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : Buf2 33 c := (ok_committed h hp).2

/-- `BufP` (`Spike.lean`: `Committed 52 33 x ∧ Sel x`), in play. -/
theorem ok_bufP {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : Committed 52 33 c ∧ Sel c :=
  ⟨ok_committed h hp, ok_sel h hp⟩

end Smb.Sim.OkInv

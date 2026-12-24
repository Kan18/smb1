import Smb.Sim.OkBuf
import Smb.Sim.Reader.Call

namespace Smb.Sim.Leaf.Ok
open Smb.Sim.OkInv Smb.Committed Smb.Sim

private theorem control_size (v : UInt8) (hn : v &&& 63 ≠ 0) :
    4 ≤ recSize v ∧ (v &&& 63).toNat ≤ 63 ∧
    (3 + (if band (v.toNat : Int) 64 != 0 then 1 else band (v.toNat : Int) 63) : Int) = recSize v :=
  Smb.Sim.OkInv.u8_all (P := fun v => v &&& 63 ≠ 0 →
    4 ≤ recSize v ∧ (v &&& 63).toNat ≤ 63 ∧
    (3 + (if band (v.toNat : Int) 64 != 0 then 1 else band (v.toNat : Int) 63) : Int) = recSize v)
    (by native_decide) v hn

/-- A chain consumes one fuel unit per record and one for the terminator.
Each record occupies at least four bytes and emits at most 63 bytes, including repeat records. -/
theorem parse_of_chain {m : Ram} {B i n : Nat} (lo : 0x300 ≤ B)
    (ch : Chain m (UInt16.ofNat B) i n) (hi : B + n ≤ 0x5FF)
    (f : Nat) (fuel : (n-i)/4 < f) (r s : Int) :
    let p := upParse m f ((B+i : Nat) : Int) r s
    p.2 = ((B+n : Nat) : Int) ∧ 133*r + 19*s ≤ p.1 ∧ p.1 ≤ 133*r + 19*s + 1330*((n-i)/4 : Nat) := by
  induction ch generalizing f r s with
  | @stop i hz =>
    cases f with
    | zero => omega
    | succ f =>
      rw [addr] at hz
      simp only [upParse, win_in (by omega : 0x300 ≤ B+i) hi, Bool.not_true, Bool.false_eq_true, ite_false,
        upRd_ram _ (by omega : B+i < 0x800), hz]
      simp
  | @cons i n hh hc next ih =>
    cases f with
    | zero => omega
    | succ f =>
      let v := m (UInt16.ofNat B + i.toUInt16 + 2)
      have sz := control_size v hc
      have endge : i + recSize v ≤ n := Reader.chain_le next
      have more : (n - (i + recSize v))/4 < f := by omega
      have inc : ((n - (i + recSize v))/4 : Nat) + 1 ≤ (n-i)/4 := by omega
      have step := ih hi f more (r+1) (s+(v &&& 63).toNat)
      have ctrl : m (UInt16.ofNat (B+i+2)) = v := by rw [← addr2, ← addr]
      have head : ((m (UInt16.ofNat (B+i))).toNat : Int) ≠ 0 := by
        rw [addr] at hh
        intro eq
        apply hh
        apply UInt8.toNat_inj.mp
        change _ = 0
        exact_mod_cast eq
      have len : band (v.toNat : Int) 63 ≠ 0 := by
        rw [(bctl v).1]
        intro eq
        apply hc
        apply UInt8.toNat_inj.mp
        change _ = 0
        exact_mod_cast eq
      have window : ((List.range (recSize v)).all fun j => upWin (((B+i : Nat) : Int) + (j : Int))) = true := by
        apply List.all_eq_true.mpr
        intro j hj
        have := List.mem_range.mp hj
        exact win_in (x := B+i+j) (by omega) (by omega)
      have nxt : (((B+i : Nat) : Int) + (recSize v : Int)) = ((B+i+recSize v : Nat) : Int) := by omega
      simp only [upParse, win_in (by omega : 0x300 ≤ B+i) (by omega : B+i ≤ 0x5FF), Bool.not_true,
        Bool.false_eq_true, ite_false, upRd_ram _ (by omega : B+i < 0x800), beq_eq_false_iff_ne.mpr head,
        show (((B+i : Nat) : Int) + 2) = ((B+i+2 : Nat) : Int) by omega,
        upRd_ram _ (by omega : B+i+2 < 0x800), ctrl, beq_eq_false_iff_ne.mpr len, sz.2.2,
        Int.toNat_natCast, window, nxt, band_id (by omega : B+i+recSize v < 0x800)]
      simp only [(bctl v).1]
      change (upParse m f ((B+i+recSize v : Nat) : Int) (r+1) (s+(v &&& 63).toNat)).2 = _ ∧ _
      rw [Nat.add_assoc]
      simp only [v] at *
      exact ⟨step.1, by omega, by omega⟩

theorem committed_parse_bounds {m : Ram} (h : Committed 52 33 m) :
    (0 ≤ b_upload_parse m 0x301 ∧ b_upload_parse m 0x301 ≤ 17290) ∧
    (0 ≤ b_upload_parse m 0x341 ∧ b_upload_parse m 0x341 ≤ 10640) := by
  obtain ⟨⟨c1,l1⟩,n,c2,l2,_⟩ := h
  have b1 := (parse_of_chain (B := 0x301) (by decide) c1 (by omega) 256 (by omega) 0 0).2
  have b2 := (parse_of_chain (B := 0x341) (by decide) c2 (by omega) 256 (by omega) 0 0).2
  simp only [Nat.add_zero, Nat.sub_zero, Int.mul_zero, Int.add_zero, Int.zero_add] at b1 b2
  change 0 ≤ b_upload_parse m 0x301 ∧ b_upload_parse m 0x301 ≤ 1330 * (((m 0x300).toNat / 4 : Nat) : Int) at b1
  change 0 ≤ b_upload_parse m 0x341 ∧ b_upload_parse m 0x341 ≤ 1330 * ((n / 4 : Nat) : Int) at b2
  exact ⟨⟨b1.1, by omega⟩, b2.1, by omega⟩

private theorem selected_pointer {m : Ram} (sel : Sel m) :
    (m 0x773 = 0 ∧ d_selPtr m = 0x301) ∨ (m 0x773 = 6 ∧ d_selPtr m = 0x341) := by
  rcases sel with h | h
  · refine Or.inl ⟨h, ?_⟩
    have z : rd m 1907 = 0 := by change ((m 0x773).toNat : Int) = 0; rw [h]; decide
    unfold d_selPtr
    rw [z]; native_decide
  · refine Or.inr ⟨h, ?_⟩
    have z : rd m 1907 = 6 := by change ((m 0x773).toNat : Int) = 6; rw [h]; decide
    unfold d_selPtr
    rw [z]; native_decide

theorem play_uploadBound_of_committed {m : Ram} (play : d_play m = true) (sel : Sel m)
    (committed : Committed 52 33 m) : c_uploadBound m = true := by
  obtain ⟨h1,h2⟩ := committed_parse_bounds committed
  simp only [c_uploadBound, play, ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  apply Or.inr
  rcases selected_pointer sel with ⟨_,p⟩ | ⟨_,p⟩ <;> rw [p] <;> omega

private theorem end_of_committed {m : Ram} {B n : Nat} (lo : 0x300 ≤ B) (hi : B+n ≤ 0x5FF)
    (len : n ≤ 52) (h : Chain m (UInt16.ofNat B) 0 n) : b_upload_end m B = ((B+n : Nat) : Int) := by
  have p := parse_of_chain lo h hi 256 (by omega) 0 0
  simp only [Nat.add_zero, Int.mul_zero, Int.add_zero] at p
  unfold b_upload_end
  rw [ite_eq_right (by omega : ¬ (upParse m 256 (B : Int) 0 0).1 < 0)]
  exact p.1

/-- The generated end/count clauses also follow from the same two committed chains.
This applies immediately after either sh3 clear. -/
theorem play_buffer_clauses {m : Ram} (play : d_play m = true) (sel : Sel m)
    (committed : Committed 52 33 m) :
    c_uploadBound m = true ∧ c_buffers m = true ∧ c_bufAll m = true ∧ c_buf2len m = true := by
  refine ⟨play_uploadBound_of_committed play sel committed, ?_⟩
  obtain ⟨⟨c1,l1⟩,n,c2,l2,counter⟩ := committed
  have e1 := end_of_committed (B := 0x301) (by decide) (by omega) l1 c1
  have e2 := end_of_committed (B := 0x341) (by decide) (by omega) (by omega : n ≤ 52) c2
  have e1' : b_upload_end m 769 = 769 + rd m 768 := e1.trans (by rfl)
  have e2' : b_upload_end m 833 = 833 + n := e2.trans (by omega)
  have nonneg : 0 ≤ rd m 768 := Int.natCast_nonneg _
  have count : rd m 832 = 0 ∨ rd m 832 = n := by
    change ((m 0x340).toNat : Int) = 0 ∨ ((m 0x340).toNat : Int) = n
    rcases counter with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  simp only [c_buffers, c_bufAll, c_buf2len, play, Bool.not_true, Bool.false_or, e1', e2',
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_cons,
    List.contains_nil, Bool.false_eq_true, or_false]
  rcases count with z | z <;> simp [z] <;> omega

#print axioms play_buffer_clauses
#print axioms committed_parse_bounds
end Smb.Sim.Leaf.Ok

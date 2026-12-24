import Smb.Sim.PipeScreen
import Smb.Sim.ChainCase

/-! From the NMI tail to the next frame, reusing Slice.tail_run. -/
namespace Smb.Sim.PipeScreen
open Smb.Plan Smb.Slice Smb.Mach Smb.Abs Smb.Routine.ParserSlice
open Smb.Model.Game.PipeScreen Smb.Model.Play

def registerCheck (k : Nat) (p : UInt8) : Bool :=
  let m := result rows[k]! p
  m.regs.s == 0xFB && m.regs.p &&& 4 != 0 && m.regs.pc == 0x8178 &&
    [0x1FD,0x1FE,0x1FF].all (fun a => !m.known a)

def beforeTail (rom : Ram) : Nat → KS → Bool
  | 0, _ => true
  | n+1, m => m.regs.pc != 0x8057 && m.regs.pc != 0x90CC && beforeTail rom n (kStep rom m)

theorem tail_checks : (List.range 22).all (fun k => statuses.all fun p =>
    registerCheck k p && beforeTail Slice.rom rows[k]!.fuel (machine rows[k]! p)) = true := by native_decide

variable {δ : Type} [Device δ]

/-- No earlier idle return or two-frame area clear in a checked screen body. -/
private theorem body_scope (rom : Ram) (stop : UInt16) (n : Nat) (m : KS) (t : Plan.Mach δ)
    (h : KM rom m t.p) (safe : kChk rom stop n m = true) (scope : beforeTail rom n m = true) :
    ∀ i < n, (Plan.Mach.run i t).p.regs.pc ≠ 0x8057 ∧ (Plan.Mach.run i t).p.regs.pc ≠ 0x90CC := by
  induction n generalizing m t with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨⟨ok,_⟩,next⟩ := (by simpa only [kChk,Bool.and_eq_true] using safe :
      (kOK rom m = true ∧ _ = true) ∧ kChk rom stop n (kStep rom m) = true)
    obtain ⟨⟨idle,clear⟩,after⟩ := (by simpa only [beforeTail,Bool.and_eq_true,bne_iff_ne] using scope :
      (m.regs.pc ≠ 0x8057 ∧ m.regs.pc ≠ 0x90CC) ∧ _)
    have step := kSim_step rom h ok
    rw [← step_p t step.bad] at step
    intro i hi
    cases i with
    | zero => exact ⟨fun e => idle (h.pc.symm.trans e),fun e => clear (h.pc.symm.trans e)⟩
    | succ i => exact ih _ _ step next after i (by omega)

private theorem interrupt {v : UInt8} (f : v &&& 0x34 = 0x24) : v &&& 4 ≠ 0 := by
  revert f; bv_decide

theorem body_returns (k : Fin 22) (t : Plan.Mach δ) (h : Admitted rows[k.val]! t.p)
    (saved : ChainCase.SavedFrame t.p.ram) :
    let row := rows[k.val]!
    let tail := Plan.Mach.run row.fuel t
    TailPre tail ∧ Code Slice.rom tail.p ∧
      ∀ i < row.fuel, (Plan.Mach.run i t).p.regs.pc ≠ 0x8057 ∧ (Plan.Mach.run i t).p.regs.pc ≠ 0x90CC := by
  let row := rows[k.val]!
  let p := t.p.regs.p
  let m := result row p
  have pass := List.all_eq_true.mp (List.all_eq_true.mp checked k.val (List.mem_range.mpr k.isLt)) p h.status
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1
  have ⟨regs,scope⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tail_checks k.val (List.mem_range.mpr k.isLt)) p h.status)
  simp only [registerCheck,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,Bool.not_eq_true'] at regs
  obtain ⟨post,frame,pc,_,_⟩ := walk Slice.rom 0x8178 row.fuel _ t (admitted_machine h) t.p.ram
    (fun _ _ => rfl) ok
  have same (a : UInt16) (ha : a ∈ [0x1FD,0x1FE,0x1FF]) (hm : a &&& 0x7FF = a) :
      (Plan.Mach.run row.fuel t).p.ram a = t.p.ram a := by
    simpa only [hm] using frame a (regs.2 a ha)
  obtain ⟨fd,fe,ff⟩ := saved
  exact ⟨⟨pc,post.s.trans regs.1.1.1,post.bad,by rw [post.p]; exact regs.1.1.2,
    tailCode post.code, by rw [same 0x1FD (by decide) (by decide)]; exact interrupt fd,
    (same 0x1FE (by decide) (by decide)).trans fe,(same 0x1FF (by decide) (by decide)).trans ff⟩,
    post.code, body_scope Slice.rom 0x8178 _ _ _ (admitted_machine h) ok scope⟩

/-- At an actual first idle return from a screen handler whose tail begins
at j, preserve every non-stack RAM byte through RTI and the next interrupt. -/
theorem handover (t : Plan.Mach δ) (k j : Nat) (done : t.Done k) (hj : j ≤ k)
    (h : TailPre (Plan.Mach.run j t)) (code : Code Slice.rom (Plan.Mach.run j t).p) :
    k = j+5 ∧ ∀ a : UInt16, a ≠ 0x1FD → a ≠ 0x1FE → a ≠ 0x1FF →
      (enterCore (Plan.Mach.run k t).core).p.ram a = (Plan.Mach.run j t).p.ram a := by
  obtain ⟨safe,p1,p2,p3,p4,p5,_,_,_,_,sp,_,_,_⟩ := tail_run _ h
  have len : k = j + 5 := by
    rcases Nat.lt_trichotomy k (j+5) with lt|eq|gt
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
      have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      have hit := done.2
      rcases small with rfl|rfl|rfl|rfl|rfl
      · rw [hd,Nat.add_zero,h.pc] at hit; cases hit
      all_goals rw [hd,mach_run_add] at hit
      all_goals first | rw [p1] at hit; cases hit | rw [p2] at hit; cases hit |
        rw [p3] at hit; cases hit | rw [p4] at hit; cases hit
    · exact eq
    · exact False.elim (done.1 _ gt (by rw [mach_run_add]; exact p5))
  refine ⟨len,?_⟩
  rw [len,mach_run_add]
  have hb := safe 5 (by decide)
  have endCode : Code Slice.rom (Plan.Mach.run 5 (Plan.Mach.run j t)).p := by
    intro a ha; rw [hb.2.2]; exact code a ha
  obtain ⟨_,_,_,_,_,_,_,_,keep,_,_⟩ := exit_of_tail (Plan.Mach.run 5 (Plan.Mach.run j t)).core endCode p5 sp hb.1
  intro a h1 h2 h3
  exact (keep a h1 h2 h3).trans (congrFun hb.2.1 a)

end Smb.Sim.PipeScreen

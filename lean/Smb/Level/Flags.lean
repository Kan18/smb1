import Smb.Level.Rows

/-!
# The flags no instruction changes by accident

Bits 2 to 5 of P (interrupts off, decimal mode, and the two unused bits) change only by `plp`, `rti`, `cli` and `sed`
(`sei` and `cld` set them to what they already are). So a run over code without those keeps `P & $3C = $24`, whatever
the hardware answers.
-/
namespace Smb.Level.Flags
open Smb.Plan Smb.Hardware Smb.CPU Smb.Sim Smb.Abs
variable {δ : Type} [Device δ]

def Q (t : Mach δ) : Prop := t.p.regs.p &&& 0x3C = 0x24

/-- The flags stay, and the cartridge does. -/
private def Keeps (m : StateM (Mach δ) α) : Prop := ∀ t, (m.run t).2.p.prg = t.p.prg ∧ (Q t → Q (m.run t).2)

private theorem seq {m : StateM (Mach δ) α} {k : α → StateM (Mach δ) β} (h : Keeps m) (f : ∀ x, Keeps (k x)) :
    Keeps (m >>= k) := fun t =>
  ⟨(f (m.run t).1 (m.run t).2).1.trans (h t).1, fun ht => (f (m.run t).1 (m.run t).2).2 ((h t).2 ht)⟩

private theorem rfl' {m : StateM (Mach δ) α}
    (h : ∀ t, ((m.run t).2.p.regs.p, (m.run t).2.p.prg) = (t.p.regs.p, t.p.prg)) : Keeps m :=
  fun t => ⟨congrArg Prod.snd (h t), fun ht => by
    have e : (m.run t).2.p.regs.p = t.p.regs.p := congrArg Prod.fst (h t)
    unfold Q at *; rw [e]; exact ht⟩

private theorem regs {f : Regs → Regs} (h : ∀ r : Regs, r.p &&& 0x3C = 0x24 → (f r).p &&& 0x3C = 0x24) :
    Keeps (δ := δ) (CPU.modRegs f) := fun t => ⟨rfl, fun ht => h t.p.regs ht⟩

private theorem nz (v : UInt8) : Keeps (δ := δ) (CPU.setNZ v) := regs fun r h => by
  simp only [CPU.FN, CPU.FZ]
  split <;> (revert h; generalize r.p = p; intro h; bv_decide)

private theorem dummy (v : Bool) (ad : UInt16) : Keeps (δ := δ) (dummyRdIf v ad) := by
  cases v <;> exact rfl' fun _ => rfl

private theorem absI (v : UInt8) (w : Bool) : Keeps (δ := δ) (aAbsI v w) := by
  unfold aAbsI
  exact seq (rfl' fun _ => rfl) (fun _ => seq (dummy _ _) (fun _ => rfl' fun _ => rfl))

private theorem absX (w : Bool) : Keeps (δ := δ) (aAbsX w) := seq (m := CPU.getRegs) (rfl' fun _ => rfl) (fun r => absI r.x w)
private theorem absY (w : Bool) : Keeps (δ := δ) (aAbsY w) := seq (m := CPU.getRegs) (rfl' fun _ => rfl) (fun r => absI r.y w)

private theorem indY (w : Bool) : Keeps (δ := δ) (aIndY w) := by
  unfold aIndY
  repeat' first | refine seq (rfl' fun _ => rfl) (fun _ => ?_) | exact seq (dummy _ _) (fun _ => rfl' fun _ => rfl)

private theorem shift (n : Nat) (v : UInt8) : Keeps (δ := δ) (shiftOp n v) := by
  unfold shiftOp
  refine seq (rfl' fun _ => rfl) (fun c => ?_)
  have low (w : UInt8) (hw : w &&& 0x3C = 0) : Keeps (δ := δ) (CPU.modRegs fun r => { r with p := (r.p &&& ~~~CPU.FC) ||| w }) :=
    regs fun r h => by simp only [CPU.FC]; revert h hw; generalize r.p = p; intro h hw; bv_decide
  split
  · exact seq (low _ (by bv_decide)) fun _ => seq (nz _) fun _ => rfl' fun _ => rfl
  · exact seq (low _ (by bv_decide)) fun _ => seq (nz _) fun _ => rfl' fun _ => rfl
  · exact seq (low _ (by bv_decide)) fun _ => seq (nz _) fun _ => rfl' fun _ => rfl
  · exact seq (low _ (by bv_decide)) fun _ => seq (nz _) fun _ => rfl' fun _ => rfl
  · exact seq (nz _) fun _ => rfl' fun _ => rfl
  · exact seq (nz _) fun _ => rfl' fun _ => rfl

private theorem seqR {k : Regs → StateM (Mach δ) β} (h : ∀ r : Regs, r.p &&& 0x3C = 0x24 → Keeps (k r))
    (hp : ∀ r t, ((k r).run t).2.p.prg = t.p.prg) : Keeps (CPU.getRegs >>= k) := fun t =>
  ⟨hp _ t, fun ht => (h _ ht t).2 ht⟩

private theorem adcP (p : UInt8) (c d : Prop) [Decidable c] [Decidable d] (h : p &&& 0x3C = 0x24) :
    (if c then (if d then p &&& ~~~(CPU.FC ||| CPU.FV) ||| CPU.FC else p &&& ~~~(CPU.FC ||| CPU.FV)) ||| CPU.FV
      else if d then p &&& ~~~(CPU.FC ||| CPU.FV) ||| CPU.FC else p &&& ~~~(CPU.FC ||| CPU.FV)) &&& 0x3C = 0x24 := by
  simp only [CPU.FC, CPU.FV]
  split <;> split <;> bv_decide

private theorem adc (m : UInt8) : Keeps (δ := δ) (CPU.adc m) := by
  unfold CPU.adc
  refine seqR (fun r0 h0 => ?_) fun _ _ => rfl
  dsimp only
  refine seq ?_ fun _ => nz _
  refine regs fun r _ => ?_
  exact adcP r0.p _ _ h0

private theorem cmpP (p : UInt8) (c : Prop) [Decidable c] (h : p &&& 0x3C = 0x24) :
    (if c then p ||| CPU.FC else p &&& ~~~CPU.FC) &&& 0x3C = 0x24 := by
  simp only [CPU.FC]
  split <;> bv_decide

private theorem cmp (r m : UInt8) : Keeps (δ := δ) (CPU.cmp r m) := by
  unfold CPU.cmp
  exact seq (regs fun r h => cmpP r.p _ h) fun _ => nz _

private theorem push (v : UInt8) : Keeps (δ := δ) (CPU.push v) := rfl' fun _ => rfl

private theorem setI : Keeps (δ := δ) (CPU.modRegs fun r => { r with p := r.p ||| CPU.FI }) := regs fun r h => by
  simp only [CPU.FI]; revert h; generalize r.p = p; intro h; bv_decide

private theorem setC : Keeps (δ := δ) (CPU.modRegs fun r => { r with p := r.p ||| CPU.FC }) := regs fun r h => by
  simp only [CPU.FC]; revert h; generalize r.p = p; intro h; bv_decide

private theorem interrupt (vec : UInt16) (b : Bool) : Keeps (δ := δ) (CPU.interrupt vec b) := by
  unfold CPU.interrupt
  refine seq (rfl' fun _ => rfl) fun _ => seq (push _) fun _ => seq (push _) fun _ => seq (rfl' fun _ => rfl) fun _ => ?_
  dsimp only
  refine seq (rfl' fun _ => rfl) fun _ => seq (rfl' fun _ => rfl) fun _ => seq (push _) fun _ => seq setI fun _ => ?_
  exact seq (rfl' fun _ => rfl) fun _ => seq (rfl' fun _ => rfl) fun _ => rfl' fun _ => rfl

private theorem pc (a : UInt16) : Keeps (δ := δ) (CPU.modRegs fun r => { r with pc := a }) := regs fun _ h => h

private theorem branch (v : Bool) : Keeps (δ := δ) (CPU.branch v) := by
  unfold CPU.branch
  refine seq (rfl' fun _ => rfl) fun off => seq (rfl' fun _ => rfl) fun polled => ?_
  split
  · refine seq (rfl' fun _ => rfl) fun _ => seq (rfl' fun _ => rfl) fun regs => ?_
    dsimp only
    generalize regs.pc + off.toUInt16 + (if off &&& 0x80 != 0 then 0xFF00 else 0) = a
    split
    · exact seq (rfl' fun _ => rfl) fun _ => seq (rfl' fun _ => rfl) fun _ => seq (rfl' fun _ => rfl) fun _ => pc a
    · exact seq (rfl' fun _ => rfl) fun _ => pc a
  · exact rfl' fun _ => rfl

private theorem wr (ad : UInt16) (v : UInt8) : Keeps (δ := δ) (CPU.wr ad v) := rfl' fun _ => rfl

private theorem rmw (ad : UInt16) (n : Nat) : Keeps (δ := δ) (CPU.rmw ad n) := by
  unfold CPU.rmw
  exact seq (rfl' fun _ => rfl) fun _ => seq (wr _ _) fun _ => seq (shift _ _) fun _ => wr _ _

private theorem setA (v : UInt8) : Keeps (δ := δ) (CPU.setA v) := seq (regs fun _ h => h) fun _ => nz v
private theorem setX (v : UInt8) : Keeps (δ := δ) (CPU.setX v) := seq (regs fun _ h => h) fun _ => nz v
private theorem setY (v : UInt8) : Keeps (δ := δ) (CPU.setY v) := seq (regs fun _ h => h) fun _ => nz v

local macro "keep_frame" : tactic => `(tactic|
  repeat' first
    | with_reducible exact absX _
    | with_reducible exact absY _
    | with_reducible exact indY _
    | with_reducible exact absI _ _
    | with_reducible exact branch _
    | with_reducible exact shift _ _
    | with_reducible exact push _
    | with_reducible exact rmw _ _
    | with_reducible exact setA _
    | with_reducible exact setX _
    | with_reducible exact setY _
    | with_reducible refine seq ?_ (fun _ => ?_)
    | exact rfl' fun _ => rfl)

private theorem alu (op : UInt8) : Keeps (δ := δ) (CPU.alu op) := by
  unfold CPU.alu
  apply seq (m := aluOperand op)
  · unfold aluOperand; split <;> keep_frame
  · intro v; cases v with
    | none => exact rfl' fun _ => rfl
    | some v =>
      refine seq (rfl' fun _ => rfl) fun _ => ?_
      dsimp only
      split
      · exact setA _
      · exact setA _
      · exact setA _
      · exact adc _
      · exact setA _
      · exact cmp _ _
      · exact adc _
      · exact rfl' fun _ => rfl

/-- The opcodes of the upload routine, and of its operand bytes. -/
def simple : List UInt8 := [0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x09,0x0A,
  0x20,0x29,0x38,0x3F,0x48,0x4A,0x60,0x65,0x68,0x78,0x85,0x8D,0x8E,0x90,0x98,0xA0,0xA9,0xAA,
  0xAC,0xAD,0xAE,0xB0,0xB1,0xB2,0xC8,0xCA,0xD0,0xED,0xF5,0xFB]

set_option maxHeartbeats 4000000 in
private theorem exec (op : UInt8) (hm : op ∈ simple) : Keeps (δ := δ) (CPU.exec op) := by
  simp only [simple,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seq (m := CPU.fetch) (rfl' fun _ => rfl) (fun _ => seq (interrupt 0xFFFE true) (fun _ => rfl' fun _ => rfl))
  · exact alu 0x01
  · exact rfl' fun _ => rfl
  · exact rfl' fun _ => rfl
  · exact rfl' fun _ => rfl
  · exact alu 0x05
  · exact seq (m := CPU.aZp) (rfl' fun _ => rfl) fun _ => rmw _ 0
  · exact rfl' fun _ => rfl
  · exact alu 0x09
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => seq (shift 0 r.a) fun _ => regs fun _ h => h
  · exact rfl' fun _ => rfl
  · exact alu 0x29
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => setC
  · exact rfl' fun _ => rfl
  · exact rfl' fun _ => rfl
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => seq (shift 1 r.a) fun _ => regs fun _ h => h
  · exact rfl' fun _ => rfl
  · exact alu 0x65
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.dummyStack) (rfl' fun _ => rfl) fun _ => seq (m := CPU.pull) (rfl' fun _ => rfl) fun _ => setA _
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => setI
  · exact rfl' fun _ => rfl
  · exact rfl' fun _ => rfl
  · exact rfl' fun _ => rfl
  · exact seq (m := CPU.flag CPU.FC) (rfl' fun _ => rfl) fun v => branch (!v)
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => setA r.y
  · exact seq (m := CPU.fetch) (rfl' fun _ => rfl) fun _ => setY _
  · exact alu 0xA9
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => setX r.a
  · exact seq (m := CPU.aAbs) (rfl' fun _ => rfl) fun a => seq (m := CPU.rd a) (rfl' fun _ => rfl) fun _ => setY _
  · exact alu 0xAD
  · exact seq (m := CPU.aAbs) (rfl' fun _ => rfl) fun a => seq (m := CPU.rd a) (rfl' fun _ => rfl) fun _ => setX _
  · exact seq (m := CPU.flag CPU.FC) (rfl' fun _ => rfl) fun v => branch v
  · exact alu 0xB1
  · exact rfl' fun _ => rfl
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => setY (r.y + 1)
  · exact seq (m := CPU.dummyPc) (rfl' fun _ => rfl) fun _ => seq (m := CPU.getRegs) (rfl' fun _ => rfl) fun r => setX (r.x - 1)
  · exact seq (m := CPU.flag CPU.FZ) (rfl' fun _ => rfl) fun v => branch (!v)
  · exact alu 0xED
  · exact alu 0xF5
  · exact rfl' fun _ => rfl

private theorem tail (op : UInt8) (hm : op ∈ simple) : Keeps (δ := δ) (CPU.stepTail op) := by
  unfold CPU.stepTail
  refine seq (exec _ hm) fun _ => seq (rfl' fun _ => rfl) fun _ => ?_
  split <;> exact rfl' fun _ => rfl

/-- One instruction at an address whose byte is in the list. -/
theorem step {t : Mach δ} (code : Code romB t.p) (good : t.p.bad = false) (hpc : 0x8000 ≤ t.p.regs.pc)
    (hm : romB t.p.regs.pc ∈ simple) (h : Q t) : Code romB (CPU.step.run t).2.p ∧ Q (CPU.step.run t).2 := by
  have rf := (Smb.Mach.relM_self t good).fetch hpc
  have op : (CPU.fetch.run t).1 = romB t.p.regs.pc := rf.1.trans (code _ hpc)
  have key := tail (δ := δ) (romB t.p.regs.pc) hm (CPU.fetch.run t).2
  rw [← op] at key
  refine ⟨fun a ha => ?_, key.2 h⟩
  exact (congrFun (key.1.trans rfl) _).trans (code a ha)

theorem sites : (List.range 65536).all (fun n => !Reader.callDom n.toUInt16 || simple.contains (romB n.toUInt16)) = true := by
  native_decide

theorem dom_rom (a : UInt16) (h : Reader.callDom a = true) : 0x8000 ≤ a := by
  simp only [Reader.callDom, Reader.inReader, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · decide
  · exact UInt16.le_trans (by decide) h.1

/-- The upload routine keeps the flags, whatever the PPU answers. -/
theorem upload {l₁ l₂ : Nat} (t : Mach δ)
    (h : At 0x80C3 0xFC t.core ∧ (0xFC : UInt8).toNat ≥ 3+2 ∧ Reader.USPre l₁ l₂ t.p.ram) (hq : Q t) (k : Nat)
    (first : ∀ j, j < k → (Mach.run j t).p.regs.pc ≠ 0x80C6) : Q (Mach.run k t) := by
  have raw := Reader.leaf_updateScreen l₁ l₂ δ t h
  have chain (j : Nat) (hj : j ≤ k) : Code romB (Mach.run j t).p ∧ Q (Mach.run j t) := by
    induction j with
    | zero => exact ⟨h.1.code, hq⟩
    | succ j ih =>
      obtain ⟨code, keep⟩ := ih (by omega)
      have safe := raw j (fun i hi => first i (by omega))
      have dom := ((raw (j+1) (fun i hi => first i (by omega))).2.1 j (by omega)).2
      rw [Slice.run_succ]
      have hd := List.all_eq_true.mp sites (Mach.run j t).p.regs.pc.toNat (List.mem_range.mpr (UInt16.toNat_lt _))
      have dom' : Reader.callDom (Mach.run j t).p.regs.pc = true := dom
      rw [show (Mach.run j t).p.regs.pc.toNat.toUInt16 = (Mach.run j t).p.regs.pc from UInt16.ofNat_toNat, dom'] at hd
      exact step code safe.1 (dom_rom _ dom') (by simpa using hd) keep
  exact (chain k (Nat.le_refl _)).2

end Smb.Level.Flags

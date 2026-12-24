import Smb.Sim.LevelPrefix
import Smb.Sim.Reader.Call

/-! The reader's PC domain, its ROM bytes and the Mach bus suffice to preserve
the level cells during an upload, including the instructions between records. -/
namespace Smb.Sim.Reader.LevelFrame
open Smb.Plan Smb.Hardware Smb.Abs Smb.Sim.LevelPrefix Smb.CPU
variable {δ : Type} [Device δ]

private def obs (a : UInt16) (t : Mach δ) := (t.p.ram a,t.p.prg)
private def Keeps (a : UInt16) (m : StateM (Mach δ) α) := ∀ t, obs a (m.run t).2 = obs a t

private theorem seq {m : StateM (Mach δ) α} {k : α → StateM (Mach δ) β} {a : UInt16}
    (h : Keeps a m) (f : ∀ x, Keeps a (k x)) : Keeps a (m >>= k) :=
  fun t => (f (m.run t).1 (m.run t).2).trans (h t)

private theorem dummy (v : Bool) (ad a : UInt16) : Keeps (δ := δ) a (dummyRdIf v ad) := by
  cases v <;> exact fun _ => rfl

private theorem ix (v : UInt8) (w : Bool) (a : UInt16) : Keeps (δ := δ) a (aAbsI v w) := by
  unfold aAbsI
  exact seq (fun _ => rfl) (fun _ => seq (dummy _ _ _) (fun _ _ => rfl))

private theorem iy (w : Bool) (a : UInt16) : Keeps (δ := δ) a (aIndY w) := by
  unfold aIndY
  repeat' first | apply seq (fun _ => rfl); intro _ | exact seq (dummy _ _ _) (fun _ _ => rfl)

private theorem br (v : Bool) (a : UInt16) : Keeps (δ := δ) a (CPU.branch v) := by
  unfold CPU.branch
  apply seq (fun _ => rfl); intro off
  apply seq (fun _ => rfl); intro polled
  split
  · apply seq (fun _ => rfl); intro _
    apply seq (fun _ => rfl); intro regs
    let dest := regs.pc + off.toUInt16 + (if off &&& 0x80 != 0 then 0xff00 else 0)
    change Keeps _ (if (dest ^^^ regs.pc) &&& 0xff00 != 0 then _ else _)
    by_cases crosses : ((dest ^^^ regs.pc) &&& 0xff00 != 0) = true
    · rw [ite_eq_left crosses]; exact fun _ => rfl
    · rw [ite_eq_right crosses]; exact fun _ => rfl
  · exact fun _ => rfl

private theorem shift (n : Nat) (v : UInt8) (a : UInt16) : Keeps (δ := δ) a (shiftOp n v) := by
  unfold shiftOp
  apply seq (fun _ => rfl); intro _
  dsimp only; split <;> exact fun _ => rfl

private theorem absX (w : Bool) (a : UInt16) : Keeps (δ := δ) a (aAbsX w) :=
  seq (m := CPU.getRegs) (fun _ => rfl) (fun r => ix r.x w a)

private theorem absY (w : Bool) (a : UInt16) : Keeps (δ := δ) a (aAbsY w) :=
  seq (m := CPU.getRegs) (fun _ => rfl) (fun r => ix r.y w a)

local macro "read_frame" : tactic => `(tactic|
  repeat' first
    | with_reducible exact absX _ _
    | with_reducible exact absY _ _
    | with_reducible exact iy _ _
    | with_reducible exact br _ _
    | with_reducible exact shift _ _ _
    | with_reducible exact ix _ _ _
    | with_reducible refine seq ?_ (fun _ => ?_)
    | exact fun _ => rfl)

private theorem aluFrame (op : UInt8) (a : UInt16) : Keeps (δ := δ) a (CPU.alu op) := by
  unfold CPU.alu
  apply seq (m := aluOperand op)
  · unfold aluOperand; split <;> read_frame
  · intro v; cases v with
    | none => exact fun _ => rfl
    | some v =>
      apply seq (fun _ => rfl); intro _
      split <;> exact fun _ => rfl

private theorem write {a ad : UInt16} (v : UInt8)
    (h : (Plain.inRam ad && a == ad &&& 0x7FF) = false) : Keeps (δ := δ) a (CPU.wr ad v) := by
  intro t
  change ((bif Plain.inRam ad && a == ad &&& 0x7FF then v else t.p.ram a),t.p.prg) = _
  rw [h]; rfl

private theorem low {a ad : UInt16} (ha : 0x200 ≤ a) (hd : ad < 0x200) (v : UInt8) :
    Keeps (δ := δ) a (CPU.wr ad v) :=
  write v (by unfold Plain.inRam; bv_decide)

private theorem pushFrame {a : UInt16} (h : 0x200 ≤ a) (v : UInt8) :
    Keeps (δ := δ) a (CPU.push v) := by
  unfold CPU.push
  apply seq (fun _ => rfl); intro r
  apply seq (fun _ => rfl); intro _
  exact low h (by bv_decide) _

private theorem rmwLow {a ad : UInt16} (ha : 0x200 ≤ a) (hd : ad < 0x200) (n : Nat) :
    Keeps (δ := δ) a (CPU.rmw ad n) := by
  unfold CPU.rmw
  exact seq (fun _ => rfl) (fun v => seq (low ha hd _) (fun _ => seq (shift _ _ _) (fun r => low ha hd r)))

private theorem interruptFrame {a : UInt16} (ha : 0x200 ≤ a) (vec : UInt16) (b : Bool) :
    Keeps (δ := δ) a (CPU.interrupt vec b) := by
  unfold CPU.interrupt
  repeat' first | with_reducible exact pushFrame ha _ | with_reducible refine seq ?_ (fun _ => ?_) | exact fun _ => rfl

/-- Collecting the non-store opcodes from the entire PC range also covers
operand bytes, since callDom deliberately overapproximates instruction starts. -/
private def simple : List UInt8 := [0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x09,0x0A,
  0x20,0x29,0x38,0x3F,0x48,0x4A,0x60,0x65,0x68,0x78,0x85,0x90,0x98,0xA0,0xA9,0xAA,
  0xAC,0xAD,0xAE,0xB0,0xB1,0xB2,0xC8,0xCA,0xD0,0xED,0xF5,0xFB]

set_option maxHeartbeats 2500000 in
private theorem simpleExec (op : UInt8) (hm : op ∈ simple) {a : UInt16} (ha : 0x200 ≤ a) :
    Keeps (δ := δ) a (CPU.exec op) := by
  simp only [simple,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seq (m := CPU.fetch) (fun _ => rfl) (fun _ => seq (interruptFrame ha 0xFFFE true) (fun _ _ => rfl))
  · exact aluFrame 0x01 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact aluFrame 0x05 a
  · exact seq (m := CPU.fetch) (fun _ => rfl) (fun z => rmwLow ha (ad := z.toUInt16) (by bv_decide) 0)
  · exact fun _ => rfl
  · exact aluFrame 0x09 a
  · exact fun _ => rfl
  · change Keeps _ (do
      let lo ← CPU.fetch
      CPU.dummyStack
      let pc := (← CPU.getRegs).pc
      CPU.push (pc >>> 8).toUInt8
      CPU.push pc.toUInt8
      let hi ← CPU.fetch
      CPU.modRegs fun r => {r with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8)})
    exact seq (m := CPU.fetch) (fun _ => rfl) (fun _ =>
      seq (m := CPU.dummyStack) (fun _ => rfl) (fun _ =>
      seq (m := CPU.getRegs) (fun _ => rfl) (fun r =>
      seq (pushFrame ha (r.pc >>> 8).toUInt8) (fun _ =>
      seq (pushFrame ha r.pc.toUInt8) (fun _ _ => rfl)))))
  · exact aluFrame 0x29 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact seq (m := dummyPc) (fun _ => rfl) (fun _ => seq (m := CPU.getRegs) (fun _ => rfl) (fun r => pushFrame ha r.a))
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact aluFrame 0x65 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact seq (m := CPU.fetch) (fun _ => rfl) (fun z => seq (m := CPU.getRegs) (fun _ => rfl) (fun r => low ha (ad := z.toUInt16) (by bv_decide) r.a))
  · exact seq (m := CPU.flag FC) (fun _ => rfl) (fun v => br (!v) a)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact aluFrame 0xA9 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact aluFrame 0xAD a
  · exact fun _ => rfl
  · exact seq (m := CPU.flag FC) (fun _ => rfl) (fun v => br v a)
  · exact aluFrame 0xB1 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact seq (m := CPU.flag FZ) (fun _ => rfl) (fun v => br (!v) a)
  · exact aluFrame 0xED a
  · exact aluFrame 0xF5 a
  · exact fun _ => rfl

private def safePC (pc : UInt16) :=
  let op := romB pc
  simple.contains op || ((op == 0x8D || op == 0x8E) &&
    cells.all (fun a => !(Plain.inRam (base (romB (pc+1)) (romB (pc+2))) &&
      a == (base (romB (pc+1)) (romB (pc+2))) &&& 0x7FF)))

private theorem reader_sites : (List.range 65536).all (fun n =>
    !callDom n.toUInt16 || safePC n.toUInt16) = true := by native_decide

private theorem tail_obs (op : UInt8) (t : Mach δ) (a : UInt16) :
    obs a ((CPU.stepTail op).run t).2 = obs a ((CPU.exec op).run t).2 := by
  let post : StateM (Mach δ) Unit := do
    if (← CPU.getRegs).p &&& FI == 0 then CPU.unsupported
    if (← CPU.nmiPolled) then CPU.nmi
  have k : Keeps a post := by
    unfold post
    apply seq (m := CPU.getRegs) (fun _ => rfl)
    intro r
    split <;> exact fun _ => rfl
  exact k ((CPU.exec op).run t).2

private theorem store_obs (v : Regs → UInt8) (t : Mach δ) (a ad : UInt16)
    (addr : (CPU.fetch16.run t).1 = ad) (noHit : (Plain.inRam ad && a == ad &&& 0x7FF) = false) :
    obs a ((CPU.st v CPU.aAbs).run t).2 = obs a t := by
  let s := (CPU.fetch16.run t).2
  have h := write (v s.p.regs) noHit s
  rw [← addr] at h
  exact h

private theorem step_obs (t : Mach δ) (code : Code romB t.p) (good : t.p.bad = false)
    (dom : callDom t.p.regs.pc = true) (a : UInt16) (ha : a ∈ cells) :
    obs a (CPU.step.run t).2 = obs a t := by
  let pc := t.p.regs.pc
  have range : 0x8000 ≤ pc ∧ pc ≤ 0xFFF0 := by
    change (pc == 0x80C3 || (0x8E92 ≤ pc && pc ≤ 0x8EF3)) = true at dom
    bv_decide
  have p1 : 0x8000 ≤ pc+1 ∧ pc+1 ≤ 0xFFF1 := by bv_decide
  have p2 : 0x8000 ≤ pc+2 := by bv_decide
  have ah : 0x200 ≤ a := by
    simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> decide
  let s := (CPU.fetch.run t).2
  have rf := (Smb.Mach.relM_self t good).fetch range.1
  have op : (CPU.fetch.run t).1 = romB pc := rf.1.trans (code pc range.1)
  change obs a ((CPU.stepTail (CPU.fetch.run t).1).run s).2 = obs a t
  rw [op,tail_obs]
  have same : obs a s = obs a t := rfl
  apply Eq.trans _ same
  have h := List.all_eq_true.mp reader_sites pc.toNat (List.mem_range.mpr pc.toNat_lt)
  have hs : safePC pc = true := by simpa [UInt16.ofNat_toNat,dom,pc] using h
  simp only [safePC,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hs
  rcases hs with h | ⟨h,hc⟩
  · exact simpleExec _ h ah s
  · have bytes := rf.2.fetch16 p1.1 p1.2
    have loc : (CPU.fetch16.run s).1 = base (romB (pc+1)) (romB (pc+2)) :=
      bytes.1.trans (by change base (t.p.prg ((pc+1) &&& 0x7FFF)) (t.p.prg ((pc+1+1) &&& 0x7FFF)) = _
                        rw [show pc+1+1 = pc+2 by bv_decide,code _ p1.1, code _ p2])
    have nh := List.all_eq_true.mp hc a ha
    simp only [Bool.not_eq_true'] at nh
    rcases h with h|h <;> rw [h]
    · exact store_obs (·.a) s a _ loc nh
    · exact store_obs (·.x) s a _ loc nh

/-- A committed upload leaves the mode, world and level bytes fixed at every
CPU instruction boundary, for every device response and both buffer choices. -/
theorem reader (l₁ l₂ : Nat) :
    Until (fun c => At 0x80C3 0xFC c ∧ (0xFC : UInt8).toNat ≥ 3+2 ∧ USPre l₁ l₂ c.p.ram) 0x80C6 := by
  intro δ _ t h k first
  have raw := leaf_updateScreen l₁ l₂ δ t h
  have chain (j : Nat) (hj : j ≤ k) :
      Code romB (Mach.run j t).p ∧ Same t.p.ram (Mach.run j t).p.ram := by
    induction j with
    | zero => exact ⟨h.1.code,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨code,keep⟩ := ih (by omega)
      have safe := raw j (fun i hi => first i (by omega))
      have dom := (raw (j+1) (fun i hi => first i (by omega))).2.1 j (by omega)
      let s := Mach.run j t
      have e (a : UInt16) (ha : a ∈ cells) := step_obs s code safe.1 dom.2 a ha
      rw [Slice.run_succ]
      refine ⟨fun ad had => ?_,fun a ha => (congrArg Prod.fst (e a ha)).trans (keep a ha)⟩
      have rom := congrArg Prod.snd (e 0x770 (by decide))
      exact (congrFun rom _).trans (code _ had)
  exact (chain k (Nat.le_refl _)).2

#print axioms reader

end Smb.Sim.Reader.LevelFrame

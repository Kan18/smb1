import Smb.Sim.LevelPrefix
import Smb.Sim.Reader.Call

/-!
# The VRAM upload keeps `$0772` and `$000E`

`Smb.Sim.Reader.LevelFrame.reader` shows that the reader called at `$80C3` keeps the cells of
`LevelPrefix.cells` (all `≥ $200`) at every instruction boundary up to the first visit of `$80C6`, for
every device response. This file proves the same for any list of cells that

* all miss the stack page (`a < $100` or `$200 ≤ a`, `OffStack`), and
* pass a site check over the reader's over-approximated pc domain `callDom` (`SitesOk`): every byte in
  the range is an opcode that writes at most to the stack (`plain`), a zero-page write (`$06` asl zp,
  `$85` sta zp) whose operand byte misses every cell, or an absolute store (`$8D`, `$8E`) whose target
  misses every cell.

`reader_cells` is the general statement; `reader_keeps` instantiates it for `$0772` (the mode's task) and
`$000E` (the player's engine routine), and `reader_seen` for those two together with the three cells of
`LevelPrefix.cells`. The site checks are `native_decide`.

Adapted from `lean/Smb/Sim/Reader/LevelFrame.lean`: `obs`, `Keeps`, `seq`, `dummy`, `ix`, `iy`, `br`,
`shift`, `absX`, `absY`, `read_frame`, `aluFrame`, `write`, `tail_obs`, `store_obs` are copied unchanged
(they are private there). `pushFrame`, `interruptFrame` and the opcode list `simple` are copied with the
hypothesis `0x200 ≤ a` replaced by `a < 0x100 ∨ 0x200 ≤ a`; `simple` is split into `plain` and `zpOps`,
and `rmwLow`/`low` are replaced by `rmwMiss`/`write` with a per-site miss condition. `step_obs` and the
final induction follow `reader`.
-/
namespace Smb.Level.ReaderKeep
open Smb Smb.Sim Smb.Plan Smb.Hardware Smb.Abs Smb.CPU
variable {δ : Type} [Device δ]
set_option linter.unusedSectionVars false

private def obs (a : UInt16) (t : Mach δ) := (t.p.ram a,t.p.prg)
private def Keeps (a : UInt16) (m : StateM (Mach δ) α) := ∀ t, obs a (m.run t).2 = obs a t

private theorem seq {m : StateM (Mach δ) α} {k : α → StateM (Mach δ) β} {a : UInt16}
    (h : Keeps a m) (f : ∀ x, Keeps a (k x)) : Keeps a (m >>= k) :=
  fun t => (f (m.run t).1 (m.run t).2).trans (h t)

/-- `seq` at one state: the continuation need only keep `a` for the value `m` returns there. -/
private theorem seqAt {m : StateM (Mach δ) α} {k : α → StateM (Mach δ) β} {a : UInt16} {t : Mach δ}
    (h : obs a (m.run t).2 = obs a t) (f : Keeps a (k (m.run t).1)) : obs a ((m >>= k).run t).2 = obs a t :=
  (f (m.run t).2).trans h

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

/-- A write to `ad` changes RAM cell `a` exactly when this is `true`. -/
def hits (ad a : UInt16) : Bool := Plain.inRam ad && a == ad &&& 0x7FF

private theorem write {a ad : UInt16} (v : UInt8)
    (h : hits ad a = false) : Keeps (δ := δ) a (CPU.wr ad v) := by
  intro t
  change ((bif Plain.inRam ad && a == ad &&& 0x7FF then v else t.p.ram a),t.p.prg) = _
  rw [show (Plain.inRam ad && a == ad &&& 0x7FF) = false from h]; rfl

private theorem stackMiss {a ad : UInt16} (ha : a < 0x100 ∨ 0x200 ≤ a) (h1 : 0x100 ≤ ad) (h2 : ad < 0x200)
    (v : UInt8) : Keeps (δ := δ) a (CPU.wr ad v) :=
  write v (by unfold hits Plain.inRam; bv_decide)

private theorem pushFrame {a : UInt16} (h : a < 0x100 ∨ 0x200 ≤ a) (v : UInt8) :
    Keeps (δ := δ) a (CPU.push v) := by
  unfold CPU.push
  apply seq (fun _ => rfl); intro r
  apply seq (fun _ => rfl); intro _
  exact stackMiss h (by bv_decide) (by bv_decide) _

private theorem rmwMiss {a ad : UInt16} (h : hits ad a = false) (n : Nat) :
    Keeps (δ := δ) a (CPU.rmw ad n) := by
  unfold CPU.rmw
  exact seq (fun _ => rfl) (fun _ => seq (write _ h) (fun _ => seq (shift _ _ _) (fun r => write r h)))

private theorem interruptFrame {a : UInt16} (ha : a < 0x100 ∨ 0x200 ≤ a) (vec : UInt16) (b : Bool) :
    Keeps (δ := δ) a (CPU.interrupt vec b) := by
  unfold CPU.interrupt
  repeat' first | with_reducible exact pushFrame ha _ | with_reducible refine seq ?_ (fun _ => ?_) | exact fun _ => rfl

/-- The opcodes of `LevelFrame.simple` that write memory only through the stack, if at all. Collected
from the entire pc range, so they cover operand bytes too. -/
def plain : List UInt8 := [0x00,0x01,0x02,0x03,0x04,0x05,0x07,0x09,0x0A,
  0x20,0x29,0x38,0x3F,0x48,0x4A,0x60,0x65,0x68,0x78,0x90,0x98,0xA0,0xA9,0xAA,
  0xAC,0xAD,0xAE,0xB0,0xB1,0xB2,0xC8,0xCA,0xD0,0xED,0xF5,0xFB]

/-- The opcodes of `LevelFrame.simple` that write the zero page: `asl zp`, `sta zp`. -/
def zpOps : List UInt8 := [0x06, 0x85]

set_option maxHeartbeats 2500000 in
private theorem plainExec (op : UInt8) (hm : op ∈ plain) {a : UInt16} (ha : a < 0x100 ∨ 0x200 ≤ a) :
    Keeps (δ := δ) a (CPU.exec op) := by
  simp only [plain,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seq (m := CPU.fetch) (fun _ => rfl) (fun _ => seq (interruptFrame ha 0xFFFE true) (fun _ _ => rfl))
  · exact aluFrame 0x01 a
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact aluFrame 0x05 a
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

set_option maxHeartbeats 2500000 in
/-- A zero-page write keeps `a` when the operand byte it fetches misses `a`. -/
private theorem zpExec (op : UInt8) (hm : op ∈ zpOps) {a : UInt16} (t : Mach δ)
    (hz : hits (CPU.fetch.run t).1.toUInt16 a = false) :
    obs a ((CPU.exec op).run t).2 = obs a t := by
  simp only [zpOps,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · show obs a ((CPU.fetch >>= fun z => CPU.rmw z.toUInt16 0).run t).2 = obs a t
    exact seqAt rfl (rmwMiss hz 0)
  · show obs a ((CPU.fetch >>= fun z => CPU.getRegs >>= fun r => CPU.wr z.toUInt16 r.a).run t).2 = obs a t
    exact seqAt rfl (seq (m := CPU.getRegs) (fun _ => rfl) (fun r => write r.a hz))

/-- The byte at `pc`, read as an opcode, cannot write any cell of `cs`. -/
def safePC (cs : List UInt16) (pc : UInt16) : Bool :=
  let op := romB pc
  plain.contains op
  || (zpOps.contains op && cs.all (fun a => !hits (romB (pc+1)).toUInt16 a))
  || ((op == 0x8D || op == 0x8E) && cs.all (fun a => !hits (base (romB (pc+1)) (romB (pc+2))) a))

/-- Every byte of the reader's pc domain is safe for `cs`. -/
def SitesOk (cs : List UInt16) : Bool :=
  (List.range 65536).all fun n => !Reader.callDom n.toUInt16 || safePC cs n.toUInt16

/-- Every cell of `cs` misses the stack page. -/
def OffStack (cs : List UInt16) : Bool := cs.all fun a => a < 0x100 || 0x200 ≤ a

/-- `Smb.Sim.LevelPrefix.Same` for a list of cells. -/
def SameAt (cs : List UInt16) (r r' : UInt16 → UInt8) : Prop := ∀ a ∈ cs, r' a = r a

/-- `Smb.Sim.LevelPrefix.Until` for a list of cells: includes the first visit to the stop and applies to
a nonterminating run. -/
def UntilAt (cs : List UInt16) (P : Plan.Core → Prop) (stop : UInt16) : Prop :=
  ∀ δ [Device δ] (t : Mach δ), P t.core → ∀ k, (∀ j < k, pcAt t j ≠ stop) →
    SameAt cs t.p.ram (Mach.run k t).p.ram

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
    (addr : (CPU.fetch16.run t).1 = ad) (noHit : hits ad a = false) :
    obs a ((CPU.st v CPU.aAbs).run t).2 = obs a t := by
  let s := (CPU.fetch16.run t).2
  have h := write (v s.p.regs) noHit s
  rw [← addr] at h
  exact h

private theorem step_obs (cs : List UInt16) (off : OffStack cs = true) (sites : SitesOk cs = true)
    (t : Mach δ) (code : Code romB t.p) (good : t.p.bad = false)
    (dom : Reader.callDom t.p.regs.pc = true) (a : UInt16) (ha : a ∈ cs) :
    obs a (CPU.step.run t).2 = obs a t := by
  let pc := t.p.regs.pc
  have range : 0x8000 ≤ pc ∧ pc ≤ 0xFFF0 := by
    change (pc == 0x80C3 || (0x8E92 ≤ pc && pc ≤ 0x8EF3)) = true at dom
    bv_decide
  have p1 : 0x8000 ≤ pc+1 ∧ pc+1 ≤ 0xFFF1 := by bv_decide
  have p2 : 0x8000 ≤ pc+2 := by bv_decide
  have ah : a < 0x100 ∨ 0x200 ≤ a := by
    have := List.all_eq_true.mp off a ha
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using this
  let s := (CPU.fetch.run t).2
  have rf := (Smb.Mach.relM_self t good).fetch range.1
  have op : (CPU.fetch.run t).1 = romB pc := rf.1.trans (code pc range.1)
  change obs a ((CPU.stepTail (CPU.fetch.run t).1).run s).2 = obs a t
  rw [op,tail_obs]
  have same : obs a s = obs a t := rfl
  apply Eq.trans _ same
  have sites' : (List.range 65536).all (fun n => !Reader.callDom n.toUInt16 || safePC cs n.toUInt16) = true :=
    sites
  have h := List.all_eq_true.mp sites' pc.toNat (List.mem_range.mpr pc.toNat_lt)
  have hs : safePC cs pc = true := by simpa [UInt16.ofNat_toNat,dom,pc] using h
  simp only [safePC,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hs
  rcases hs with (h | ⟨h,hc⟩) | ⟨h,hc⟩
  · exact plainExec _ h ah s
  · have b1 : (CPU.fetch.run s).1 = romB (pc+1) := (rf.2.fetch p1.1).1.trans (code _ p1.1)
    have nh := List.all_eq_true.mp hc a ha
    simp only [Bool.not_eq_true'] at nh
    rw [← b1] at nh
    exact zpExec _ h s nh
  · have bytes := rf.2.fetch16 p1.1 p1.2
    have loc : (CPU.fetch16.run s).1 = base (romB (pc+1)) (romB (pc+2)) :=
      bytes.1.trans (by change base (t.p.prg ((pc+1) &&& 0x7FFF)) (t.p.prg ((pc+1+1) &&& 0x7FFF)) = _
                        rw [show pc+1+1 = pc+2 by bv_decide,code _ p1.1, code _ p2])
    have nh := List.all_eq_true.mp hc a ha
    simp only [Bool.not_eq_true'] at nh
    rcases h with h|h <;> rw [h]
    · exact store_obs (·.a) s a _ loc nh
    · exact store_obs (·.x) s a _ loc nh

/-- A committed upload leaves every cell of `cs` fixed at every CPU instruction boundary up to the first
visit of `$80C6`, for every device response, when the cells miss the stack page and pass the site check.
`w ∈ cs` only supplies a cell for carrying the ROM through the run. -/
theorem reader_cells (cs : List UInt16) (off : OffStack cs = true) (sites : SitesOk cs = true)
    (w : UInt16) (hw : w ∈ cs) (l₁ l₂ : Nat) :
    UntilAt cs (fun c => At 0x80C3 0xFC c ∧ (0xFC : UInt8).toNat ≥ 3+2 ∧ Reader.USPre l₁ l₂ c.p.ram)
      0x80C6 := by
  intro δ _ t h k first
  have raw := Reader.leaf_updateScreen l₁ l₂ δ t h
  have chain (j : Nat) (hj : j ≤ k) :
      Code romB (Mach.run j t).p ∧ SameAt cs t.p.ram (Mach.run j t).p.ram := by
    induction j with
    | zero => exact ⟨h.1.code,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨code,keep⟩ := ih (by omega)
      have safe := raw j (fun i hi => first i (by omega))
      have dom := (raw (j+1) (fun i hi => first i (by omega))).2.1 j (by omega)
      let s := Mach.run j t
      have e (a : UInt16) (ha : a ∈ cs) := step_obs cs off sites s code safe.1 dom.2 a ha
      rw [Slice.run_succ]
      refine ⟨fun ad had => ?_,fun a ha => (congrArg Prod.fst (e a ha)).trans (keep a ha)⟩
      have rom := congrArg Prod.snd (e w hw)
      exact (congrFun rom _).trans (code _ had)
  exact (chain k (Nat.le_refl _)).2

theorem sites_keeps : SitesOk [0x772, 0x0E] = true := by native_decide

/-- **The upload keeps the mode's task `$0772` and the player's engine routine `$000E`**, at every
instruction boundary through the first visit of `$80C6`, for every device response. -/
theorem reader_keeps (l₁ l₂ : Nat) :
    UntilAt [0x772, 0x0E]
      (fun c => At 0x80C3 0xFC c ∧ (0xFC : UInt8).toNat ≥ 3+2 ∧ Reader.USPre l₁ l₂ c.p.ram) 0x80C6 :=
  reader_cells _ (by decide) sites_keeps 0x772 (by decide) l₁ l₂

theorem sites_seen : SitesOk [0x770, 0x75F, 0x75C, 0x772, 0x0E] = true := by native_decide

/-- The same for the three cells of `LevelPrefix.cells` and `$0772`, `$000E` together. -/
theorem reader_seen (l₁ l₂ : Nat) :
    UntilAt [0x770, 0x75F, 0x75C, 0x772, 0x0E]
      (fun c => At 0x80C3 0xFC c ∧ (0xFC : UInt8).toNat ≥ 3+2 ∧ Reader.USPre l₁ l₂ c.p.ram) 0x80C6 :=
  reader_cells _ (by decide) sites_seen 0x770 (by decide) l₁ l₂

/-- The call shape of `Smb.Level.Upload` (`Reader.LevelFrame.reader 52 33 δ t ⟨_, by decide, us⟩ k first a _`). -/
example {δ : Type} [Device δ] (t : Mach δ) (h : At 0x80C3 0xFC t.core) (us : Reader.USPre 52 33 t.p.ram)
    (k : Nat) (first : ∀ j < k, pcAt t j ≠ 0x80C6) : (Mach.run k t).p.ram 0x0E = t.p.ram 0x0E :=
  reader_keeps 52 33 δ t ⟨h, by decide, us⟩ k first 0x0E (by decide)


end Smb.Level.ReaderKeep

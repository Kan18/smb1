import Smb.Bound.SweepScan
import Smb.Bound.SweepProfile
import Smb.Level.Pipe.Spec
import Smb.Slice.Frame41

/-!
# From arbitrary-device execution to a complete handler guarantee

Reuses the cartridge tail proof and the 33,654-cycle clear proof. The
handler decomposition below adapts Slice.Frame41.slice_of_checks and
Sim.RealHandlerTail without assuming the entry is a frame-41 load. Only
the small T3 invariant is needed for the interior of InitializeMemory.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice
open Smb.Level.Pipe

set_option maxRecDepth 4096
variable {δ : Type} [Device δ]

theorem flags (v : UInt8) : regP.mem v = true ↔ POk v := by
  have all : v ∈ allBytes := List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr v.toNat_lt, UInt8.ofNat_toNat⟩
  simp [regP,VS.mem,POk,all]

/-- This equality is not a consequence of two independent byte masks.
Keep it separately, so later movement proofs get the real interrupt flags. -/
def Aligned (c : Plan.Core) := c.p.regs.p = c.p.ram 0x1FD

theorem boot_aligned {c : Plan.Core} (h : Boot.Start c) : Aligned c := by
  unfold Aligned
  rw [h.1, h.2.2.2.2 _ (by decide) (by decide)]
  native_decide

theorem start_covers {c : Plan.Core} (h : Boot.Start c) : Code cart c.p ∧ Fits cold c.p := by
  obtain ⟨r,_,b,cart_ok,ram⟩ := h
  constructor
  · intro a _
    exact cart_ok _ (by bv_decide)
  · refine ⟨?_,?_,rfl,rfl,rfl,?_,?_,b,by simp [Node.view],?_,by simp⟩
    · rw [r]; rfl
    · rw [r]; rfl
    · rw [r]; exact (flags _).mpr rfl
    · rw [r]; decide
    · intro i
      by_cases hlt : i.toNat < 0x800
      · have hi : i < 0x800 := UInt16.lt_iff_toNat_lt.mpr hlt
        have lookup : gAt cold.g i = coldRam i := by
          simp [cold,entry,gAt,Array.getD,hlt]
        rw [lookup]
        by_cases free : i ∈ Boot.freeCells
        · simp [coldRam,free,VS.mem]
        · simp [coldRam,free,VS.mem,ram i hi free]
      · simp [cold,entry,gAt,Array.getD,hlt,VS.mem]

theorem Fits.byte {s : Node} {p : Plain} (h : Fits s p) {a v} (hb : eqByte s.g a v = true) :
    p.ram a = v := by simpa [VS.mem] using VS.sub_sound hb (h.glob a)

theorem Fits.ne {s : Node} {p : Plain} (h : Fits s p) {a v} (hb : excludes s.g a v = true) :
    p.ram a ≠ v := by
  intro eq
  have m := h.glob a
  rw [eq] at m
  simp [excludes,m] at hb

theorem Fits.quiet {s : Node} {p : Plain} (h : Fits s p) (hq : quiet s.g = true) :
    pipeSpec.out p.ram = false := by
  simp only [Smb.Bound.Sweep.quiet,Bool.or_eq_true,Bool.and_eq_true] at hq
  rcases hq with no | ⟨⟨w,l⟩,t | e⟩
  · simp [pipeSpec,leftRam,pipeRam,h.ne no]
  · simp [pipeSpec,leftRam,pipeRam,h.byte w,h.byte l,h.ne t]
  · simp [pipeSpec,leftRam,pipeRam,h.byte w,h.byte l,h.ne e]

/-- Only the component used by clear_cost, not the area load's other two
tables. This is the T3 check from Smb.Slice.Checks. -/
theorem clear_checked : checkT3 = true := by native_decide

def Site (p : Plain) : Prop := Code cart p ∧ p.bad = false ∧ p.regs.s = 0xF7 ∧ POk p.regs.p

/-- Adapted from Smb.Bound.CoreAssemblySim.clear_cycles: avoid bringing the
large model-side imports into this purely physical argument. -/
theorem paid_cycles (t : Plan.Mach δ) {i n} (lt : i < n) (call : ClearCall t i)
    (site : Site (Plan.Mach.run i t).p) (hit : pcAt t n = 0x8178) :
    ∃ m, i ≤ m ∧ m ≤ n ∧ clearCost ≤ cycles t i m := by
  obtain ⟨code,bad,sp,fl⟩ := site
  have irq (v : UInt8) (p : POk v) : v &&& 4 ≠ 0 := by
    unfold POk at p; bv_decide
  apply clear_cost clear_checked t i n lt _ call.1 call.2 hit
  refine ⟨code,inv_of_entry (T3_parts clear_checked).2.2.1 ?_⟩
  exact ⟨call.1,sp,rfl,rfl,by simp [clearBox,single,VS.mem,call.2],
    (p32_mem _).mpr fl,irq _ fl,bad,by simp [clearBox],fun _ => rfl,fun _ _ => rfl⟩

structure Local (t : Plan.Mach δ) (i : Nat) : Prop where
  safe : (Plan.Mach.run i t).p.bad = false
  quiet : pipeSpec.out (Plan.Mach.run i t).p.ram = false
  busy : pcAt t i ≠ Plan.idlePC
  rom : 0x8000 ≤ pcAt t i
  rmw : ¬ RmwCtrl t i
  ctrl : ¬ Enables t i
  site : ClearCall t i → Site (Plan.Mach.run i t).p

theorem local_of_move {I : States} {t : Plan.Mach δ} {i : Nat} {e}
    (hc : Code cart (Plan.Mach.run i t).p) (mv : Move titleScan I e (Plan.Mach.run i t).p) :
    Local t i := by
  obtain ⟨s,hs,_,good⟩ := mv.here
  change gate s = true at good
  simp only [gate,allows,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at good
  obtain ⟨⟨⟨rd,busy⟩,q⟩,site⟩ := good
  have a := hs.source [] (fun _ => false)
  have r : rmwOkBox (s.view []) = true := rd
  have next := (mv.next (Plan.Mach.run i t) rfl hc).2.1
  refine ⟨hs.bad,hs.quiet q,fun eq => busy (hs.pc.symm.trans eq),pc_of_box a r,
    not_rmw_of_box hc a r,not_enables ?_,?_⟩
  · rw [Slice.run_succ]; exact next
  · rintro ⟨pc,y⟩
    rcases site with (h | h) | ⟨sp,flagsOk⟩
    · exact absurd (hs.pc.symm.trans pc) h
    · have v := hs.y; rw [y] at v; exact (Bool.false_ne_true (h.symm.trans v)).elim
    · exact ⟨hc,hs.bad,hs.sp.trans sp,(flags _).mp (VS.sub_sound flagsOk hs.p)⟩

def Before (t : Plan.Mach δ) (n : Nat) := ∀ j < n, pcAt t j ≠ 0x8178

def Check (s : Node) (fuel : Nat) (ord : Order := pins) := passes (ordered ord) fuel s back
def results (s : Node) (fuel : Nat) (ord : Order := pins) := (run (ordered ord) fuel s).ends

structure Prefix (s : Node) (fuel : Nat) (t : Plan.Mach δ) (j : Nat) (ord : Order) : Prop where
  code : Code cart (Plan.Mach.run j t).p
  safe : (Plan.Mach.run j t).p.bad = false
  quiet : pipeSpec.out (Plan.Mach.run j t).p.ram = false
  busy : pcAt t j ≠ Plan.idlePC
  early : pcAt t j ≠ 0x8178 → Local t j
  atTail : pcAt t j = 0x8178 → ∃ m ∈ results s fuel ord, Fits m.node (Plan.Mach.run j t).p ∧
    back m = true ∧ (m.seen = true → t.Clears j)

theorem prefix_of_check {s : Node} {fuel} {ord : Order} (check : Check s fuel ord) (t : Plan.Mach δ)
    (code : Code cart t.p) (fit : Fits s t.p) :
    ∀ j, Before t j → Prefix s fuel t j ord := by
  obtain ⟨I,first,closed⟩ := passes_sound check
  have reach : ∀ j, Before t j → Code cart (Plan.Mach.run j t).p ∧
      ∃ e, I e (Plan.Mach.run j t).p ∧ (e = true → t.Clears j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨code,false,first t.p fit,by simp⟩
    | succ j ih =>
      intro before
      obtain ⟨hc,e,he,paid⟩ := ih fun k hk => before k (by omega)
      rcases closed _ _ he with mv | ⟨m,_,hm,end_,_⟩
      · obtain ⟨newcode,_,d,next,seen⟩ := mv.next (Plan.Mach.run j t) rfl hc
        rw [Slice.run_succ]
        refine ⟨newcode,d,next,?_⟩
        intro hd
        rcases seen hd with prev | here
        · obtain ⟨i,hi,hi'⟩ := paid prev
          exact ⟨i,by omega,hi'⟩
        · exact ⟨j,by omega,here⟩
      · exact (before j (by omega) (hm.2.pc.trans (beq_iff_eq.mp end_))).elim
  intro j before
  obtain ⟨hc,e,he,paid⟩ := reach j before
  rcases closed _ _ he with mv | ⟨m,mem,hm,end_,bk⟩
  · have loc := local_of_move (I := I) (e := e) (i := j) (t := t) hc ⟨mv.here,mv.next⟩
    refine ⟨hc,loc.safe,loc.quiet,loc.busy,fun _ => loc,?_⟩
    intro atTail
    obtain ⟨n,fit,stop,_⟩ := mv.here
    have yes : (ordered ord).stop n = true := beq_iff_eq.mpr (fit.pc.symm.trans atTail)
    exact absurd yes (by simp [stop])
  · have pc : pcAt t j = 0x8178 := hm.2.pc.trans (beq_iff_eq.mp end_)
    exact ⟨hc,hm.2.bad,hm.2.quiet (Bool.and_eq_true_iff.mp bk).2,by rw [pc];decide,
      fun ne => (ne pc).elim,fun _ => ⟨m,mem,hm.2,bk,fun h => paid (hm.1.symm.trans h)⟩⟩

/- Adapted from Smb.Sim.RealHandlerTail: no model imports. -/
structure Instruction (t : Plan.Mach δ) (j : Nat) : Prop where
  rom : 0x8000 ≤ pcAt t j
  noClear : pcAt t j ≠ 0x90CC
  noRmw : ¬ RmwCtrl t j

theorem Instruction.shift (t : Plan.Mach δ) (n j : Nat) :
    Instruction (Plan.Mach.run n t) j ↔ Instruction t (n+j) := by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;>
    first | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using a
          | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using b
          | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using c

theorem tail_instructions (t : Plan.Mach δ) (h : Slice.TailPre t) (hc : Smb.Abs.Code cart t.p) :
    (∀ j < 5, Instruction t j ∧ (Enables t j → j = 3)) ∧
    (∀ j ≤ 5, (Plan.Mach.run j t).p.bad = false) ∧ pcAt t 5 = Plan.idlePC := by
  obtain ⟨safe,p1,p2,p3,p4,p5,c1,c2,c3,c5,_⟩ := Slice.tail_run t h
  refine ⟨?_,fun j hj => (safe j hj).1,p5⟩
  intro j hj
  have crt : Smb.Abs.Code cart (Plan.Mach.run j t).p := fun a ha => by
    rw [(safe j (by omega)).2.2]; exact hc a ha
  have p0 : (Plan.Mach.run 0 t).p.regs.pc = 0x8178 := h.pc
  have basic {a : UInt16} (p : (Plan.Mach.run j t).p.regs.pc = a) (lo : 0x8000 ≤ a) (ne : a ≠ 0x90CC)
      {op : UInt8} (byte : Slice.rom a = op) (ra : rmwAbs op = false) (rx : rmwAbsX op = false) :
      Instruction t j := by
    refine ⟨by simpa only [pcAt,p] using lo, by simpa only [pcAt,p] using ne, Slice.not_rmw_of_op ?_ ra rx⟩
    rw [p, Slice.memAt_rom crt a lo, byte]
  obtain ⟨r0,_,_,r3,r4,_,r6,_,_,r9,_⟩ := Slice.rom_facts
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨basic p0 (by decide) (by decide) r0 rfl rfl, fun he => (Slice.not_enables c1 he).elim⟩
  · exact ⟨basic p1 (by decide) (by decide) r3 rfl rfl, fun he => (Slice.not_enables (Or.inl c2) he).elim⟩
  · exact ⟨basic p2 (by decide) (by decide) r4 rfl rfl, fun he => (Slice.not_enables (Or.inl c3) he).elim⟩
  · exact ⟨basic p3 (by decide) (by decide) r6 rfl rfl, fun _ => rfl⟩
  · exact ⟨basic p4 (by decide) (by decide) r9 rfl rfl, fun he => (Slice.not_enables (Or.inl c5) he).elim⟩


private theorem saved (p : UInt8) (h : POk p) :
    p &&& 4 ≠ 0 ∧ (p &&& 0xEF) ||| 0x20 = p ∧ p ||| 4 = p := by
  unfold POk at h; bv_decide

/-- The RTI and the next NMI rewrite the stack with its previous values.
We thus keep *every* checked RAM fact, not a whitelisted subset. -/
theorem tail_resume {m : Mark} (t : Plan.Mach δ) (hc : Code cart t.p)
    (pc : t.p.regs.pc = 0x8178) (hf : Fits m.node t.p) (hb : back m = true) :
    TailPre t ∧
    (let next := enterCore (Plan.Mach.run 5 t).core
     Code cart next.p ∧ Fits (entry m.node.g) next.p ∧ next.p.ram = t.p.ram ∧ Aligned next) := by
  simp only [back,Bool.and_eq_true,beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨sp,st⟩,lo⟩,hi⟩,_⟩ := hb
  have hp := VS.sub_sound st (hf.glob 0x1FD)
  obtain ⟨irq,id1,id2⟩ := saved _ ((flags _).mp hp)
  have pre : TailPre t := ⟨pc,hf.sp.trans sp,hf.bad,hf.i,tailCode hc,irq,hf.byte lo,hf.byte hi⟩
  obtain ⟨safe,_,_,_,_,pc5,_,_,_,_,sp5,_,_,p5⟩ := tail_run t pre
  obtain ⟨bad,ram,prg⟩ := safe 5 (by decide)
  have code : Code cart (Plan.Mach.run 5 t).p := fun a ha => by rw [prg]; exact hc a ha
  obtain ⟨epc,_,_,esp,ep,eff,efe,efd,eram,eprg,ebad⟩ :=
    exit_of_tail (Plan.Mach.run 5 t).core code pc5 sp5 bad
  let next := enterCore (Plan.Mach.run 5 t).core
  have eq : next.p.ram = t.p.ram := by
    funext i
    by_cases h1 : i = 0x1FD
    · subst i
      change next.p.ram 0x1FD = ((Plan.Mach.run 5 t).p.regs.p &&& 0xEF) ||| 0x20 at efd
      rw [efd,p5,id1,id1]
    by_cases h2 : i = 0x1FE
    · subst i; exact efe.trans (hf.byte lo).symm
    by_cases h3 : i = 0x1FF
    · subst i; exact eff.trans (hf.byte hi).symm
    exact (eram _ h1 h2 h3).trans (congrFun ram i)
  have ep' : next.p.regs.p = t.p.ram 0x1FD := by
    change next.p.regs.p = (Plan.Mach.run 5 t).p.regs.p ||| 4 at ep
    rw [ep,p5,id1,id2]
  have code' : Code cart next.p := by
    intro a ha
    change next.p.prg = (Plan.Mach.run 5 t).p.prg at eprg
    rw [eprg]; exact code a ha
  refine ⟨pre,code',⟨epc,esp,rfl,rfl,rfl,?_,?_,ebad,by simp [Node.view],?_,by simp⟩,eq,ep'.trans (congrFun eq _).symm⟩
  · change regP.mem next.p.regs.p = true
    rw [ep']; exact hp
  · change next.p.regs.p &&& 4 ≠ 0
    rw [ep']; exact irq
  · intro i
    change (gAt m.node.g i).mem (next.p.ram i) = true
    rw [eq]; exact hf.glob i

structure Return (s : Node) (fuel : Nat) (t : Plan.Mach δ) (k : Nat) (m : Mark) (ord : Order := pins) : Prop where
  mem : m ∈ results s fuel ord
  price : m.seen = true → t.Clears k
  code : Code cart (enterCore (Plan.Mach.run k t).core).p
  fit : Fits (entry m.node.g) (enterCore (Plan.Mach.run k t).core).p
  ram : (enterCore (Plan.Mach.run k t).core).p.ram = (Plan.Mach.run k t).p.ram
  aligned : Aligned (enterCore (Plan.Mach.run k t).core)

theorem handlerWith {s : Node} {fuel} {ord : Order} (check : Check s fuel ord) (t : Plan.Mach δ)
    (code : Code cart t.p) (fit : Fits s t.p) (k : Nat) (hin : t.Inside k) :
    (Plan.Mach.run k t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run k t).p.ram = false ∧
    RegPc δ t k ∧ (pcAt t k = Plan.idlePC → ∃ m, Return s fuel t k m ord) := by
  have pre := prefix_of_check check t code fit
  by_cases hit : ∃ j, j ≤ k ∧ pcAt t j = 0x8178
  · obtain ⟨m,hm,pc,first⟩ := first_hit k hit
    have initial := pre m first
    have below (j : Nat) (hj : j < m) : Local t j :=
      (pre j (fun i hi => first i (by omega))).early (first j hj)
    obtain ⟨out,member,atEnd,bk,paid⟩ := initial.atTail pc
    obtain ⟨tailPre,code',fit',ram,aligned⟩ := tail_resume (Plan.Mach.run m t) initial.code pc atEnd bk
    obtain ⟨instr,_,ret⟩ := tail_instructions _ tailPre initial.code
    obtain ⟨safe,p1,p2,p3,p4,_⟩ := tail_run _ tailPre
    have returned : pcAt t (m + 5) = Plan.idlePC := by
      rw [pcAt,mach_run_add]; exact ret
    have bound : k ≤ m + 5 := Nat.le_of_not_lt fun hk => hin _ hk returned
    have after (j : Nat) (hj : m ≤ j) (hl : j < k) :
        Instruction t j ∧ (Enables t j → j = m + 3) := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨ins,en⟩ := instr d (by omega)
      refine ⟨(Instruction.shift t m d).mp ins,?_⟩
      intro a
      have e : Enables (Plan.Mach.run m t) d := by
        simpa only [Enables,nmiOn,Nat.add_assoc,← mach_run_add] using a
      rw [en e]
    have enabled (j : Nat) (hj : j < k) (e : Enables t j) : j = m+3 := by
      rcases Nat.lt_or_ge j m with b | a
      · exact (below j b).ctrl e |>.elim
      · exact (after j a hj).2 e
    have ok : RegPc δ t k := by
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · intro j _ hj e
        rw [enabled j hj e]
        exact ⟨by omega,by simpa using pc,fun _ => returned⟩
      · intro i j lt hj call e
        have ilt : i < m := by
          apply Nat.lt_of_not_ge
          intro ge
          exact (after i ge (by omega)).1.noClear call.1
        obtain ⟨d,di,dm,cyc⟩ := paid_cycles t ilt call ((below i ilt).site call) pc
        have := enabled j hj e
        exact ⟨d,di,by omega,cyc⟩
      · intro j hj
        rcases Nat.lt_or_ge j m with b | a
        · exact (below j b).rmw
        · exact (after j a hj).1.noRmw
      · intro j hj
        rcases Nat.lt_or_ge j m with b | a
        · exact (below j b).rom
        · exact (after j a hj).1.rom
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨bad,keep,_⟩ := safe d (by omega)
    refine ⟨by rw [mach_run_add]; exact bad,by rw [mach_run_add,keep];exact initial.quiet,ok,?_⟩
    intro done
    have hd : d = 5 := by
      rw [pcAt,mach_run_add] at done
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl|rfl|rfl|rfl|rfl|rfl
      · exact absurd (tailPre.pc.symm.trans done) (by decide)
      · exact absurd (p1.symm.trans done) (by decide)
      · exact absurd (p2.symm.trans done) (by decide)
      · exact absurd (p3.symm.trans done) (by decide)
      · exact absurd (p4.symm.trans done) (by decide)
      · rfl
    subst d
    refine ⟨out,member,?_,?_,?_,?_,?_⟩
    · intro h
      obtain ⟨i,hi,z⟩ := paid h
      exact ⟨i,by omega,z⟩
    · rw [mach_run_add]; exact code'
    · rw [mach_run_add]; exact fit'
    · rw [mach_run_add]; exact ram.trans keep.symm
    · rw [mach_run_add]; exact aligned
  · have before (j) (hj : j ≤ k) : pcAt t j ≠ 0x8178 := fun pc => hit ⟨j,hj,pc⟩
    have loc (j) (hj : j ≤ k) : Local t j := (pre j (fun i hi => before i (by omega))).early (before j hj)
    have last := loc k (by omega)
    exact ⟨last.safe,last.quiet,⟨⟨fun j _ h => fun e => ((loc j (by omega)).ctrl e).elim,
      fun _ j _ h _ e => ((loc j (by omega)).ctrl e).elim,
      fun j h => (loc j (by omega)).rmw⟩,fun j h => (loc j (by omega)).rom⟩,
      fun pc => (last.busy pc).elim⟩

theorem handler {s : Node} {fuel} (check : Check s fuel) (t : Plan.Mach δ)
    (code : Code cart t.p) (fit : Fits s t.p) (k : Nat) (hin : t.Inside k) :
    (Plan.Mach.run k t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run k t).p.ram = false ∧
    RegPc δ t k ∧ (pcAt t k = Plan.idlePC → ∃ m, Return s fuel t k m) :=
  handlerWith (ord := pins) check t code fit k hin

#print axioms handler
end Smb.Bound.Sweep

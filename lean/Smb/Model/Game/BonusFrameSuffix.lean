import Smb.Model.Game.BonusFrameRows

/-! Current-machine form of the BonusL3Post transport. The no-early-return
induction is adapted from Smb.Sim.PipeScreenTail.body_scope. -/
namespace Smb.Model.Game.BonusFrame
open Smb Smb.Plan Smb.Abs Smb.Sim Smb.Routine.ParserSlice Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Routine.BonusHandleCoin
open Smb.Sim.PipeScreen (beforeTail)
open Smb.Mach (step_p mach_run_add)
variable {δ : Type} [Device δ]

structure Admitted (k : Fin 4) (ab : UInt8) (s : Plain) : Prop where
  pc : s.regs.pc = 0xB15D
  sp : s.regs.s = 0xF7
  status : s.regs.p ∈ statusValues
  pad : ab ∈ abValues
  code : Code Slice.rom s
  good : s.bad = false
  matchCells : ∀ a v, (a,v) ∈ cells k ab → s.ram (a &&& 0x7FF) = v

private theorem admitted_machine {k ab s} (h : Admitted k ab s) :
    KM Slice.rom (input k ab s.regs.p) s := by
  refine { pc := h.pc, s := h.sp, p := rfl, a := fun hx => Bool.noConfusion hx,
           x := fun hx => Bool.noConfusion hx, y := fun hx => Bool.noConfusion hx, code := h.code,
           bad := h.good, ram := ?_ }
  intro i hi
  obtain ⟨a,d,mem,addr,val⟩ := ramOfL_spec (cells k ab) i hi
  change s.ram (i &&& 0x7FF) = (ramOfL _).getD _ 0
  rw [val,← addr]; exact h.matchCells _ _ mem

theorem scope_of_check (rom : Ram) (stop : UInt16) (n : Nat) (m : KS) (t : Plan.Mach δ)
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

private theorem terrain_mask : bonusTCells.all (fun i => (i &&& 0x7FF) == i) = true := by decide

def duration (k : Fin 4) := seeds[k.val]!.fuel + 5

/-- Actual collision return through the next hardware entry on any completion of
the row, including every prior saved A and all 416 block-buffer bytes. -/
theorem suffix (k : Fin 4) (ab : UInt8) (t : Plan.Mach δ) (h : Admitted k ab t.p)
    (saved : ChainCase.SavedFrame t.p.ram) (off : t.ctrl &&& 0x80 = 0) :
    let out := enterCore (Plan.Mach.run (duration k) t).core
    t.Done (duration k) ∧ out.p.regs.pc = 0x8082 ∧ out.p.ram 0x0D = ab ∧
    tR out.p.ram = withA (tR t.p.ram) (ab &&& 0x80) ∧
    (∀ j < 416, out.p.ram (1280+j).toUInt16 = t.p.ram (1280+j).toUInt16) ∧
    bufMapOf out.p.ram = bufMapOf t.p.ram := by
  let fuel := seeds[k.val]!.fuel
  let tail := Plan.Mach.run fuel t
  let m := input k ab t.p.regs.p
  let n := outputs k ab t.p.regs.p
  have pre := admitted_machine h
  have pass := List.all_eq_true.mp (List.all_eq_true.mp (checked k) ab h.pad) _ h.status
  simp only [verdict,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok,scope⟩,sp⟩,irq⟩,stack⟩,knownA⟩,valueA⟩,_⟩,_⟩,motion⟩,buffer⟩ := pass
  obtain ⟨post,fr,pc,ctrl,_⟩ := Smb.Sim.PipeScreen.walk Slice.rom 0x8178 fuel m t pre t.p.ram
    (fun _ _ => rfl) ok
  have stage : Stage (fun _ => True) tail.p.ram 0x8178 0xFB tail.core :=
    ⟨⟨pc,post.code,post.bad,post.p ▸ irq,by change (Plan.Mach.run fuel t).ctrl &&& 0x80 = 0; rw [ctrl]; exact off,post.s.trans sp⟩,fun _ _ => rfl,trivial,
      by simp [FrameOk,frameS]⟩
  have sk (a : UInt16) (ha : a ∈ [0x1FD,0x1FE,0x1FF]) (hm : a &&& 0x7FF = a) :
      tail.p.ram a = t.p.ram a := by simpa only [hm] using fr a (stack a ha)
  have sv : ChainCase.SavedFrame tail.p.ram := by
    unfold ChainCase.SavedFrame
    rw [sk 0x1FD (by decide) (by decide),sk 0x1FE (by decide) (by decide),sk 0x1FF (by decide) (by decide)]
    exact saved
  obtain ⟨done,_,entry,_,_,_,eqRam,_⟩ := ChainCase.tail_next tail stage sv
  have early := scope_of_check Slice.rom 0x8178 fuel m t pre ok scope
  have total : t.Done (fuel+5) := by
    refine ⟨?_,by rw [mach_run_add]; exact done.2⟩
    intro i hi
    by_cases lt : i < fuel
    · exact (early i lt).1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    rw [mach_run_add]; exact done.1 j (by omega)
  refine ⟨total,?_⟩
  have nextRam : (enterCore (Plan.Mach.run (duration k) t).core).p.ram = tail.p.ram := by
    change (enterCore (Plan.Mach.run (fuel+5) t).core).p.ram = _
    rw [mach_run_add]; exact eqRam
  have nextPC : (enterCore (Plan.Mach.run (duration k) t).core).p.regs.pc = 0x8082 := by
    change (enterCore (Plan.Mach.run (fuel+5) t).core).p.regs.pc = _
    rw [mach_run_add]; exact entry
  rw [nextRam]
  have latch : tail.p.ram 0x0D = ab := (post.ram 0x0D knownA).trans valueA
  have buf (j : Nat) (hj : j < 416) : tail.p.ram (1280+j).toUInt16 = t.p.ram (1280+j).toUInt16 := by
    have mask : ∀ j : Fin 416, (1280+j.val).toUInt16 &&& 0x7FF = (1280+j.val).toUInt16 := by native_decide
    simpa only [mask ⟨j,hj⟩] using fr (1280+j).toUInt16 (buffer j (List.mem_range.mpr hj))
  refine ⟨nextPC,latch,?_,buf,bufMapOf_congr ?_⟩
  · let ref : Ram := fun i => if i = 0x0D then ab else t.p.ram i
    change tR tail.p.ram = tR ref
    apply BonusHead.tR_congr
    intro i hi
    by_cases e : i = 0x0D
    · subst i; exact latch
    simp only [ref,if_neg e]
    have keep := motion i hi
    simp only [beq_iff_eq,keeps,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at keep
    have mk := beq_iff_eq.mp (List.all_eq_true.mp terrain_mask i hi)
    rcases keep with a | b | ⟨c,d⟩
    · contradiction
    · simpa only [mk] using fr i b
    · cases hn : n.known i with
      | false => simpa only [mk] using fr i hn
      | true => simpa only [mk] using ((post.ram i hn).trans (d.trans (pre.ram i c).symm))
  · intro i lo hi
    have l := UInt16.le_iff_toNat_le.mp lo
    have u := UInt16.le_iff_toNat_le.mp hi
    change 1280 ≤ i.toNat at l
    change i.toNat ≤ 1695 at u
    have eq : 1280+(i.toNat-1280) = i.toNat := by omega
    simpa only [eq,UInt16.ofNat_toNat] using buf (i.toNat-1280) (by omega)

#print axioms suffix
end Smb.Model.Game.BonusFrame

import Smb.Sim.RealHandlerBody
import Smb.Sim.RealHandlerRun
import Smb.Sim.EntryPrologue

/-!
# The real-entry wide handler

The entry control byte is unrestricted. The five ROM prologue instructions
establish the NMI-off stage at 808F. Good applies in the staged body; the
five tail instructions have their own hardware regularity proof.

The outcome retains the full model RAM agreement and an actual RAM invariant.
To start another run one additionally needs its initial buffer predicate E₀.
-/
namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Hardware Smb.Model.Play

structure Entry (I : Ram → Prop) (r : Ram) (c : Plan.Core) : Prop where
  pc : c.p.regs.pc = 0x8082
  sp : c.p.regs.s = 0xFC
  code : Smb.Abs.Code romB c.p
  bad : c.p.bad = false
  i : c.p.regs.p &&& 4 ≠ 0
  agree : AgreeM c.p.ram r
  inv : I c.p.ram

def Next {E} (F : FnsW E) (Inv : E → Ram → Prop) (e : E) (r : Ram) (c : Plan.Core) : Prop :=
  ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ e r, Entry (Inv o.2) o.1 c ∧ ChainCase.SavedFrame c.p.ram

/-- Recover the full input predicate for the next invocation when the outgoing
invariant supplies the initial buffer condition. -/
theorem Next.entry {E} {F : FnsW E} {Inv : E → Ram → Prop} {E₀ : Ram → Prop} {e r c}
    (h : Next F Inv e r c)
    (restore : ∀ e x, Inv e x → E₀ x) :
    ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ e r, Entry (fun x => Inv o.2 x ∧ E₀ x) o.1 c ∧
      ChainCase.SavedFrame c.p.ram := by
  obtain ⟨j₁,j₂,o,hm,he,hs⟩ := h
  exact ⟨j₁,j₂,o,hm,{ he with inv := ⟨he.inv,restore o.2 _ he.inv⟩ },hs⟩

variable {δ : Type} [Device δ]

theorem phasePrefix {t : Mach δ} {I r} (h : EntryPrologue.Prefix I r t) :
    Prefix t (Stage I r 0x808F 0xFC) := by
  refine ⟨h.bad, fun j hj => ?_, fun j hj => ?_, h.stage⟩
  · obtain ⟨a,b,c,_⟩ := h.instr j hj
    exact ⟨a,b,c⟩
  · refine ⟨?_,(h.instr j hj).2.2.2⟩
    rw [h.pc j hj]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl <;> decide

omit [Device δ] in
theorem tailPre {t : Mach δ} {I r} (h : Stage I r 0x8178 0xFB t.core) (s : ChainCase.SavedFrame t.p.ram) :
    Slice.TailPre t := by
  have bit {v : UInt8} (hv : v &&& 0x34 = 0x24) : v &&& 4 ≠ 0 := by bv_decide
  exact ⟨h.here.pc,h.here.sp,h.here.bad,h.here.i,Slice.tailCode h.here.code,bit s.1,s.2.1,s.2.2⟩

theorem close_out {E} {t : Mach δ} {F : FnsW E} {Inv : E → Ram → Prop} {e r}
    (out : TailOut F Inv e r t.core) (s : ChainCase.SavedFrame t.p.ram) :
    t.Done 5 ∧ Next F Inv e r (enterCore (Mach.run 5 t).core) := by
  obtain ⟨j₁,j₂,o,mem,h⟩ := out
  obtain ⟨done,sp,pc,sp',bad,code,_,inv,agree,saved⟩ := ChainCase.tail_next t h s
  obtain ⟨safe,_⟩ := Slice.tail_run t (tailPre h s)
  have cart : Smb.Abs.Code romB (Mach.run 5 t).p := fun a ha => by
    rw [(safe 5 (by decide)).2.2]; exact h.here.code a ha
  obtain ⟨_,_,_,_,flags,_⟩ := Slice.exit_of_tail (Mach.run 5 t).core cart done.2 sp (safe 5 (by decide)).1
  have bit (v : UInt8) : (v ||| 4) &&& 4 ≠ 0 := by bv_decide
  exact ⟨done,j₁,j₂,o,mem,⟨pc,sp',code,bad,by rw [flags]; exact bit _,agree,inv⟩,saved⟩

/-- The remaining tail boundary fact. Stage at FB carries an empty caller
frame list, so the body invariant must supply the actual interrupt frame. -/
def SavedAtTail (t : Mach δ) : Prop :=
  ∀ m, TailVisit t m → ChainCase.SavedFrame (Mach.run m t).p.ram

structure Result (t : Mach δ) (R : Plan.Core → Prop) : Prop where
  prefixSafe : ∀ k, t.Inside k → t.Clean k → (Mach.run k t).p.bad = false ∧ RegPc δ t k
  firstTail : ∀ m, t.Inside m → t.Clean m → (∀ j < m, pcAt t j ≠ 0x8178) → pcAt t m = 0x8178 →
    t.Done (m+5) ∧ R (enterCore (Mach.run (m+5) t).core)
  enabledReturn : ∀ k, t.Done k → t.Clean k → nmiOn t k = true → R (enterCore (Mach.run k t).core)

/-- The wide handler with the actual 8082 entry predicate. All body rows and
their hypotheses are exactly those of handler_runW. -/
theorem handler {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0W E}
    (PG : PlayKeepsG G) (A : ∀ e, FactsW (fun x => inPlay x = true) (Inv e) E₀ E₁ E₂ lim1 lim2)
    (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) (e : E) (r : Ram) (t : Mach δ)
    (h : Entry (fun x => Inv e x ∧ E₀ x) r t.core) (save : SavedAtTail t) :
    Result t (Next G.full Inv e r) := by
  have hm := lt80_of_ctl ((ctl_P_iff _).mp ((sh1_P_iff _).mp ((A e).pSh1 _ h.inv)))
  have five := EntryPrologue.prefix (I := fun x => Inv e x ∧ E₀ x) t h.code h.pc h.sp h.bad h.i hm h.agree h.inv
  have pre := phasePrefix five
  have run := body PG A L O e r
  have tail (m : Nat) (v : TailVisit t m) (q : TailOut G.full Inv e r (Mach.run m t).core) :=
    close_out (t := Mach.run m t) q (save m v)
  refine ⟨regular pre run ?_,fun m => ?_,fun k d c on => completed_on pre run ?_ k d c on tail⟩
  · intro m v q
    have saved := save m v
    obtain ⟨_,_,_,_,stage⟩ := q
    exact ⟨tailPre stage saved,stage.here.code⟩
  · intro hin hc first hit
    exact completed pre run m hin hc first hit tail
  · have off : (Mach.run 5 t).ctrl &&& 0x80 = 0 := five.stage.here.nmiOff
    simp [nmiOn,off]

#print axioms handler
end Smb.Sim.RealHandler

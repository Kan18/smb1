import Smb.Hardware.Inv

/-!
# One instruction of the NES keeps the invariant

`step_pi`: from a configuration inside a frame, the next instruction keeps the run part of the
invariant, by cases on the phase (`pro_step`, `body_step`, `read_step`, `wait_step`, `idle_step'`,
`dead_step`, and `entry_step` when the instruction takes an NMI). `frame_pi`: a frame boundary
keeps it. `final_pi`: at any configuration, the NES is related to a `Mach` state on which `bad`
is clear and the event `S.out` does not show.
-/
namespace Smb.Hardware.Steps
open Smb Smb.Plan Smb.Goal Smb.Level TapeSim Lem Glob Inv

/-- What the proof takes from its caller, for the device `Tape`: an invariant `G q c` of entry
states `c` and frames `q` charged since frame 32. Everything is asked only before frame `frames`. -/
structure Ctx (S : Spec) (G : Nat → Plan.Core → Prop) (frames : Nat) : Prop where
  H : Hyps
  run : ∀ q (t : Mach Tape), 32 + q < frames → G q t.core → ∀ k, t.Inside k → S.Clean t k →
    (Mach.run k t).p.bad = false ∧ RegPc Tape t k ∧ S.out (Mach.run k t).p.ram = false
  next : ∀ q (t : Mach Tape), 32 + q < frames → G q t.core → ∀ k, t.Done k → S.Clean t k →
    ∃ q', (q' ≤ q + 1 ∨ (q' ≤ q + 2 ∧ t.Clears k)) ∧ G q' (enterCore (Mach.run k t).core)

/-! ## Small facts -/

theorem pc_eq {o : Obs} {X : Mach Tape} (h : TRel o X) : X.p.regs.pc = o.w.nes.pc :=
  (congrArg Regs.pc h.regs).symm

theorem nmiOn_eq {o : Obs} {t : Mach Tape} {j : Nat} (h : TRel o (Mach.run j t)) : nmiOn t j = c7 o.w.nes := by
  unfold nmiOn c7; rw [h.ctrl]

theorem trel_of_w {o o' : Obs} {X : Mach Tape} (hw : o'.w = o.w) (h : TRel o X) : TRel o' X := by
  obtain ⟨w, l, b⟩ := o
  obtain ⟨w', l', b'⟩ := o'
  simp only at hw
  subst hw
  exact ⟨h.regs, h.ram, h.size, h.prg, h.ctrl, h.dead, h.fault, h.dma⟩

theorem trel_start {o : Obs} {X : Mach Tape} (b : UInt8) (h : TRel o X) : TRel (startO b o) X :=
  ⟨h.regs, h.ram, h.size, h.prg, h.ctrl, h.dead, h.fault, h.dma⟩

theorem proPC_ne (i : Nat) : proPC i ≠ idlePC ∧ proPC i ≠ 0x8178 := by
  unfold proPC; split <;> decide

theorem waitPC_idle (p : Nat) (h : p ≤ 3) : waitPC p ≠ idlePC := by
  match p, h with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

theorem waitPC_90 (p : Nat) : waitPC p ≠ 0x90CC := by
  unfold waitPC; split <;> decide

theorem idle_not_rmw {s : NES} (hp : s.prg = prg) (hpc : s.pc = idlePC) : ¬ RmwCtrlN s := by
  have e : memN s s.pc = 0x4C := by
    rw [hpc]; unfold memN idlePC; rw [hp]
    simp only [show ¬ ((0x8057 : UInt16) < 0x2000) by decide, ↓reduceIte]
    exact (Prod.mk.inj prg57).1
  unfold RmwCtrlN
  simp only [e]
  intro h
  rcases h with h | h <;> exact absurd h.1 (by decide)

theorem meff_nd (m : Nat) {s : NES} (h : s.frameDone = false) : meff m s = m := by simp [meff, h]

theorem meff_start (m : Nat) (b : UInt8) {s : NES} (h : s.frameDone = true) :
    meff (m + 1) (startFrame b s) = meff m s := by simp [meff, h, startFrame]

/-! ## Shared steps -/

section
variable {S : Spec} {Λ : List UInt8} {t : Mach Tape} {j : Nat} {o : Obs}

/-- One instruction of a live prefix that takes no NMI before its end. -/
theorem live_adv (hL : Live S Λ t j o) (hpc : o.w.nes.pc ≠ idlePC) (hq : (stepQ.run o).2.hij = false)
    (hpre : (ostep o).log <+: Λ) (hcl : S.okN (CPU.step.run o.w.nes).2 = true) :
    Lem.Rel Λ (stepQ.run o).2 (Mach.run (j + 1) t) ∧ t.Inside (j + 1) ∧ S.Clean t (j + 1) := by
  have hR : Lem.Rel Λ (stepQ.run o).2 (Mach.run (j + 1) t) := by
    rw [run_succQ]; exact adv hL.rel (log_q o hpre) hq
  have hin : t.Inside (j + 1) := fun i hi => by
    by_cases h : i < j
    · exact hL.inside i h
    · have : i = j := by omega
      subst this; rw [pc_eq hL.rel.1]; exact hpc
  have hc1 : S.ok (Mach.run (j + 1) t).p.ram = true := by
    by_cases hp : Bus.nmiPolled (stepQ.run o).2 = true
    · rw [nes_poll o hp] at hcl
      have hRn := adv_nmi hR (log_nmi o hp hpre)
      rw [okN_eq S hRn.1] at hcl
      rw [← enter_ok S]; exact hcl
    · rw [nes_nopoll o (by simpa using hp)] at hcl
      rw [← okN_eq S hR.1]; exact hcl
  have hcl' : S.Clean t (j + 1) := fun i hi => by
    by_cases h : i ≤ j
    · exact hL.clean i h
    · have : i = j + 1 := by omega
      subst this; exact hc1
  exact ⟨hR, hin, hcl'⟩

end

theorem clock_step (H : Hyps) {fc e E w L m : Nat} {s : NES} (hr : Reach s) (hnd : s.frameDone = false)
    (hk : Clock fc e E w L m s) :
    ∃ w' L', Clock fc e (E + ((CPU.step.run s).2.cyc - s.cyc).toNat) w' L' m (CPU.step.run s).2 := by
  have hc := H.clock s hr hnd
  simp only at hc
  obtain ⟨_, _, _, _, _, hnw, hw⟩ := hc
  have hf := hk.frame
  rw [meff_nd m hnd] at hf
  by_cases hd : (CPU.step.run s).2.frameDone = true
  · obtain ⟨Lw, h1, h2, h3⟩ := hw hd
    refine ⟨w + 1, L + Lw, hk.e_lo, ?_, ?_, ?_⟩
    · have := hk.sum; omega
    · have := hk.lsum; omega
    · simp only [meff, hd, ↓reduceIte]; omega
  · have hd' : (CPU.step.run s).2.frameDone = false := by simpa using hd
    have h1 := hnw hd'
    refine ⟨w, L, hk.e_lo, ?_, hk.lsum, ?_⟩
    · have := hk.sum; omega
    · rw [meff_nd m hd']; omega

theorem cyc_step (H : Hyps) {Λ : List UInt8} {t : Mach Tape} {j E : Nat} {o : Obs} (hcy : CycInv t j E)
    (hR : Lem.Rel Λ o (Mach.run j t)) (hr : Reach o.w.nes) (hnd : o.w.nes.frameDone = false)
    (hpre : (stepQ.run o).2.log <+: Λ) (hq : (stepQ.run o).2.hij = false) :
    CycInv t (j + 1) (E + ((CPU.step.run o.w.nes).2.cyc - o.w.nes.cyc).toNat) := by
  intro i i' hii hi'
  obtain ⟨l, hl⟩ := stepQ_sim.1 o
  have hd := drop_split hl hpre
  have hc := H.cyc o (Mach.run j t) l _ hR.1 hr hnd hq hl (by rw [hR.2, hd])
  by_cases h : i' ≤ j
  · have := hcy i i' hii h; omega
  · have : i' = j + 1 := by omega
    subst this
    by_cases h2 : i = j + 1
    · subst h2; rw [cycles_self]; omega
    · have h3 := cycles_step t i j
      have h4 := hcy i j (by omega) (Nat.le_refl _)
      rw [run_succQ] at h3
      omega

theorem waitR_step (H : Hyps) {fc R m : Nat} {s : NES} (hr : Reach s) (hnd : s.frameDone = false)
    (hw : WaitR fc R m s) (hpv : (CPU.step.run s).2.nmiPending = true → (CPU.step.run s).2.vbl = true) :
    WaitR fc R m (CPU.step.run s).2 := by
  have hc := H.clock s hr hnd
  simp only at hc
  obtain ⟨_, _, _, _, _, hnw, _⟩ := hc
  have hm := meff_nd m hnd
  have hlo : m ≤ meff m (CPU.step.run s).2 := by unfold meff; omega
  refine ⟨hw.lo, by have := hw.hi; omega, fun hlt => ?_⟩
  obtain ⟨hfp, hv, _⟩ := hw.inv (by omega)
  have hd : (CPU.step.run s).2.frameDone = false := by
    cases e : (CPU.step.run s).2.frameDone
    · rfl
    · have := hw.hi; simp only [meff, e, ↓reduceIte] at hlt; omega
  have h1 := hnw hd
  have hv' : (CPU.step.run s).2.vbl = false := by
    cases e : (CPU.step.run s).2.vbl
    · rfl
    · rcases H.vblUp s hr hnd hv e with h | h
      · omega
      · rw [hd] at h; cases h
  refine ⟨by omega, hv', ?_⟩
  cases e : (CPU.step.run s).2.nmiPending
  · rfl
  · rw [hpv e] at hv'; cases hv'

/-- The idle loop's instruction leaves the `Mach` state where it is; on the tape, it is the same
state with the device moved on. -/
theorem fixed_step {S : Spec} {Λ : List UInt8} {t : Mach Tape} {k : Nat} {o : Obs} (hF : Fixed S t k o)
    (hprg : o.w.nes.prg = prg) (hpc : o.w.nes.pc = idlePC) (hq : (stepQ.run o).2.hij = false)
    (hpre : (stepQ.run o).2.log <+: Λ) :
    ∃ Z : Mach Tape, Lem.Rel Λ (stepQ.run o).2 Z ∧ Z.p = (Mach.run k t).p ∧ Z.ctrl = (Mach.run k t).ctrl := by
  let X := Mach.run k t
  let Y : Mach Tape := { X with dev := ⟨Λ.drop o.log.length⟩ }
  have hY : Lem.Rel Λ o Y := ⟨trel_congr hF.rel rfl rfl rfl rfl rfl, rfl⟩
  have hR := adv hY hpre hq
  have hpcY : Y.p.regs.pc = idlePC := by
    show (Mach.run k t).p.regs.pc = idlePC; rw [pc_eq hF.rel]; exact hpc
  have hprgY : ∀ a : UInt16, a < 0x8000 → Y.p.prg a = prg.get! a.toNat := fun a ha => by
    have h := hF.rel.prg a
    have e : a &&& 0x7FFF = a := by bv_decide (config := { enums := false })
    rw [e, hprg] at h
    exact h.symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := idle_step Y hpcY hprgY hF.iflag
  refine ⟨{ X with dev := (stepQ.run Y).2.dev }, ⟨trel_congr hR.1 h1.symm h2.symm h3.symm h4.symm h5.symm, hR.2⟩,
    rfl, rfl⟩

theorem trel_of_fixedZ {o : Obs} {X Z : Mach Tape} (h : TRel o Z) (hp : Z.p = X.p) (hc : Z.ctrl = X.ctrl) :
    TRel o X := trel_congr h (by rw [hp]) (by rw [hp]) (by rw [hp]) (by rw [hc]) (by rw [hp])

/-! ## The phases -/

section
variable {S : Spec} {G : Nat → Plan.Core → Prop} {frames : Nat} {Λ : List UInt8} {m : Nat} {o : Obs}
  {q : Nat} {t : Mach Tape} {fc : Nat}

/-- An NMI at the end of `rti` or of the idle loop's `jmp`: the run that has returned after `k`
instructions is linked to the new one, entered in this frame. -/
theorem entry_step (C : Ctx S G frames) (hm : m < frames) (hfc : fc ≤ m) (hreach : Reach o.w.nes) (hnd : o.w.nes.frameDone = false)
    (hpre : (ostep o).log <+: Λ) (hcl : S.okN (CPU.step.run o.w.nes).2 = true)
    (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (k : Nat) (hd : t.Done k) (hc : S.Clean t k)
    (Z : Mach Tape) (hRZ : Lem.Rel Λ (stepQ.run o).2 Z) (hZ : Z.p = (Mach.run k t).p)
    (hZc : Z.ctrl = (Mach.run k t).ctrl)
    (p : Nat) (hp1 : 3 ≤ p) (hp2 : p ≤ 4) (hW : WaitF p o.w.nes) (hpc : o.w.nes.pc = waitPC p)
    (hpol : Bus.nmiPolled (stepQ.run o).2 = true)
    (R : Nat) (hwr : WaitR fc R m o.w.nes) (hclr : t.Clears k → fc + 2 ≤ R) :
    PI S G Λ m (ostep o) := by
  obtain ⟨_, hpro⟩ := C.H.entry o p hreach hnd hp1 hp2 hW hpc
    ((pc_eq hRZ.1).symm.trans (by rw [hZ]; exact hd.2)) hpol
  have hRn := adv_nmi hRZ (log_nmi o hpol hpre)
  have hs' := nes_poll o hpol
  rw [ostep_poll o hpol]
  generalize hn' : (CPU.nmi.run (stepQ.run o).2).2 = n at hRn hpro hs'
  have hcore : (CPU.nmi.run Z).2.core = enterCore (Mach.run k t).core := by
    have e : Z.core = (Mach.run k t).core := by
      show (⟨Z.p, Z.ctrl⟩ : Plan.Core) = ⟨(Mach.run k t).p, (Mach.run k t).ctrl⟩
      rw [hZ, hZc]
    rw [← e]; exact enter_core Z
  obtain ⟨q', hq', hG'⟩ := C.next q t (by omega) hG k hd hc
  rw [← hcore] at hG'
  have hRm : R ≤ m := by
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨hfp, hv, _⟩ := hwr.inv (by rw [meff_nd m hnd]; exact hlt)
    have hv' : (CPU.step.run o.w.nes).2.vbl = true := by rw [hs']; exact hpro.2.1
    rcases C.H.vblUp o.w.nes hreach hnd hv hv' with h | h
    · omega
    · rw [hs', hpro.2.2.2.2.2.2.2.2.2.2.2.1] at h; cases h
  have hqm : 32 + q' ≤ m := by
    have := hwr.lo
    rcases hq' with h | ⟨h, hc⟩
    · omega
    · have := hclr hc; omega
  have hrel : TRel { n with hij := false } (CPU.nmi.run Z).2 := trel_of_w (o := n) rfl hRn.1
  have hcl0 : S.ok (CPU.nmi.run Z).2.p.ram = true := by
    rw [hs'] at hcl; rw [← okN_eq S hRn.1]; exact hcl
  have hin0 : (CPU.nmi.run Z).2.Inside 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  have hc0 : S.Clean (CPU.nmi.run Z).2 0 := fun i hi => by
    have : i = 0 := by omega
    subst this; exact hcl0
  have hb0 := (C.run q' _ (by omega) hG' 0 hin0 hc0).1
  refine ⟨q', _, m, hG', hqm, Nat.le_refl _, Phase.pro 0 (fp n.w.nes) 0 0 0 (by decide) hpro
    ⟨⟨hrel, hRn.2⟩, hin0, hc0, hb0, rfl⟩ ⟨hpro.2.2.2.2.2.2.1, by simp, by simp, ?_⟩
    (fun i i' h1 h2 => by have : i' = 0 := by omega
                          subst this; have : i = 0 := by omega
                          subst this; rw [cycles_self]; exact Nat.le_refl _)
    (fun _ h => absurd h (Nat.not_lt_zero _))⟩
  show meff m n.w.nes = m + 0
  rw [meff_nd m hpro.2.2.2.2.2.2.2.2.2.2.2.1]; rfl

theorem pro_step (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (i e E w L : Nat) (hi : i < 5) (hp : ProOk i o.w.nes) (hL : Live S Λ t i o)
    (hk : Clock fc e E w L m o.w.nes) (hcy : CycInv t i E) (hpcs : ∀ i', i' < i → pcAt t i' ≠ 0x8178) :
    PI S G Λ m (ostep o) := by
  obtain ⟨hpol, hhij, _, hnext, hbody⟩ := C.H.pro o i hi hreach hp
  have hq : (stepQ.run o).2.hij = false := hhij.trans hL.hij
  have hpcI : o.w.nes.pc ≠ idlePC := by rw [hp.1]; exact (proPC_ne i).1
  obtain ⟨hR, hin, hcl'⟩ := live_adv hL hpcI hq hpre hcl
  obtain ⟨hbad, _, _⟩ := C.run q t (by omega) hG (i + 1) hin hcl'
  have hs' := nes_nopoll o hpol
  obtain ⟨w', L', hk'⟩ := clock_step C.H hreach hnd hk
  have hcy' := cyc_step C.H hcy hL.rel hreach hnd (log_q o hpre) hq
  rw [hs'] at hk' hcy'
  rw [ostep_nopoll o hpol]
  have hL' : Live S Λ t (i + 1) (stepQ.run o).2 := ⟨hR, hin, hcl', hbad, hq⟩
  have hpcs' : ∀ i', i' < i + 1 → pcAt t i' ≠ 0x8178 := fun i' h => by
    by_cases h' : i' < i
    · exact hpcs i' h'
    · have : i' = i := by omega
      subst this; unfold pcAt; rw [pc_eq hL.rel.1, hp.1]; exact (proPC_ne _).2
  refine ⟨q, t, fc, hG, hqf, hfc, ?_⟩
  by_cases h4 : i < 4
  · exact Phase.pro (i + 1) e _ w' L' (by omega) (hnext h4) hL' hk' hcy' hpcs'
  · have hb := hbody (by omega)
    have hi4 : i + 1 = 5 := by omega
    by_cases hpc5 : (stepQ.run o).2.w.nes.pc = idlePC
    · refine Phase.dead (i + 1) ⟨⟨hin, by rw [pc_eq hR.1]; exact hpc5⟩, hcl', hbad, ?_, hR.1, hq⟩ hb hpc5
      have := hbad; rw [run_succQ] at this ⊢; exact stepQ_I _ this
    · exact Phase.body (i + 1) e _ w' L' (by omega) hb hpc5 hL' hk' hcy' hpcs'

theorem read_step (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (j e E w L : Nat) (hj : 5 ≤ j) (hb : BodyOk o.w.nes) (hpc8 : o.w.nes.pc = 0x8178)
    (hL : Live S Λ t j o) (hk : Clock fc e E w L m o.w.nes) (hcy : CycInv t j E) :
    PI S G Λ m (ostep o) := by
  obtain ⟨hpol, hhij, hW0, hpc0, hvbl⟩ := C.H.read o hreach hnd hb hpc8
  have hq : (stepQ.run o).2.hij = false := hhij.trans hL.hij
  obtain ⟨hR, hin, hcl'⟩ :=
    live_adv hL (by rw [hpc8]; decide) hq hpre hcl
  obtain ⟨hbad, _, _⟩ := C.run q t (by omega) hG (j + 1) hin hcl'
  have hs' := nes_nopoll o hpol
  have hc := C.H.clock o.w.nes hreach hnd
  simp only at hc
  obtain ⟨hlt, _, hl2, _, _, hnw, _⟩ := hc
  rw [hs'] at hnw
  rw [ostep_nopoll o hpol]
  generalize hqq : (stepQ.run o).2 = o' at hR hpc0 hW0 hvbl hs' hnw hq
  have hf := hk.frame
  rw [meff_nd m hnd] at hf
  have hsum := hk.sum
  have hls := hk.lsum
  have hel := hk.e_lo
  let R := meff m o'.w.nes + (if o'.w.nes.frameDone = false ∧ 342 ≤ fp o.w.nes then 1 else 0)
  have hmq : meff m o'.w.nes = m + (if o'.w.nes.frameDone then 1 else 0) := rfl
  have hwr : WaitR fc R m o'.w.nes := by
    refine ⟨?_, ?_, fun hlt' => ?_⟩
    · show fc + 1 ≤ meff m o'.w.nes + _
      rw [hmq]
      by_cases hw0 : w = 0
      · subst hw0
        cases e1 : o'.w.nes.frameDone
        · have : 342 ≤ fp o.w.nes := by omega
          simp [this]; omega
        · simp; omega
      · split <;> split <;> omega
    · show meff m o'.w.nes + _ ≤ meff m o'.w.nes + 1
      split <;> omega
    · have hR1 : (o'.w.nes.frameDone = false ∧ 342 ≤ fp o.w.nes) := by
        by_cases hn : (o'.w.nes.frameDone = false ∧ 342 ≤ fp o.w.nes)
        · exact hn
        · simp only [R, hn, ↓reduceIte] at hlt'
          omega
      have hfq := hnw hR1.1
      have hv : o'.w.nes.vbl = false := by
        cases ev : o'.w.nes.vbl
        · rfl
        · rcases hvbl ev with h | h
          · omega
          · rw [hR1.1] at h; cases h
      refine ⟨by omega, hv, ?_⟩
      cases ep : o'.w.nes.nmiPending
      · rfl
      · rw [hW0.2.2.2.2.2.1 ep] at hv; cases hv
  have hclr : clearCost ≤ E → fc + 2 ≤ R := fun hce => by
    have hce' : 30000 ≤ E := hce
    show fc + 2 ≤ meff m o'.w.nes + _
    rw [hmq]
    by_cases hw0 : w = 0
    · subst hw0; omega
    · by_cases hw1 : w = 1
      · subst hw1
        have : 342 ≤ fp o.w.nes := by omega
        cases e1 : o'.w.nes.frameDone
        · simp [this]; omega
        · simp; omega
      · split <;> split <;> omega
  have h90 : ∀ i, j ≤ i → i ≤ j + 1 + 0 → pcAt t i ≠ 0x90CC := fun i h1 h2 => by
    by_cases h : i = j
    · subst h; unfold pcAt; rw [pc_eq hL.rel.1, hpc8]; decide
    · have : i = j + 1 := by omega
      subst this; unfold pcAt; rw [pc_eq hR.1, hpc0]; decide
  exact ⟨q, t, fc, hG, hqf, hfc, Phase.wait 0 j R E (by omega) hj hW0 hpc0 ⟨hR, hin, hcl', hbad, hq⟩
    hwr hcy hclr h90 (fun h => absurd h (by decide))⟩

theorem body_step (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (j e E w L : Nat) (hj : 5 ≤ j) (hb : BodyOk o.w.nes) (hpcI : o.w.nes.pc ≠ idlePC)
    (hL : Live S Λ t j o) (hk : Clock fc e E w L m o.w.nes) (hcy : CycInv t j E)
    (hpcs : ∀ i, i < j → pcAt t i ≠ 0x8178) :
    PI S G Λ m (ostep o) := by
  by_cases hpc8 : o.w.nes.pc = 0x8178
  · exact read_step C hm hreach hnd hpre hcl hG hqf hfc j e E w L hj hb hpc8 hL hk hcy
  obtain ⟨hhij, hdead, hprg, hrest⟩ := C.H.body o hreach hnd hb
  have hq : (stepQ.run o).2.hij = false := hhij.trans hL.hij
  obtain ⟨hR, hin, hcl'⟩ := live_adv hL hpcI hq hpre hcl
  obtain ⟨hbad, ⟨⟨hreg1, _, hreg3⟩, hrom⟩, _⟩ := C.run q t (by omega) hG (j + 1) hin hcl'
  have hnr : ¬ RmwCtrlN o.w.nes := fun h => hreg3 j (Nat.lt_succ_self j) ((rmw_iff j hL.rel.1).1 h)
  have hpc8000 : 0x8000 ≤ o.w.nes.pc := by
    have := hrom j (Nat.lt_succ_self j); unfold pcAt at this; rwa [pc_eq hL.rel.1] at this
  obtain ⟨hpol, hpend⟩ := hrest hpc8000 hnr
  have hs' := nes_nopoll o hpol
  obtain ⟨w', L', hk'⟩ := clock_step C.H hreach hnd hk
  have hcy' := cyc_step C.H hcy hL.rel hreach hnd (log_q o hpre) hq
  rw [hs'] at hk' hcy'
  rw [ostep_nopoll o hpol]
  have hc7 : c7 (stepQ.run o).2.w.nes = false := by
    cases ec : c7 (stepQ.run o).2.w.nes
    · rfl
    · exfalso
      have hen : Enables t j := ⟨by rw [nmiOn_eq hL.rel.1]; exact hb.1, by rw [nmiOn_eq hR.1]; exact ec⟩
      obtain ⟨h3, h8, _⟩ := hreg1 j hj (Nat.lt_succ_self j) hen
      exact hpcs (j - 3) (by omega) h8
  have hb' : BodyOk (stepQ.run o).2.w.nes := by
    refine ⟨hc7, ?_, hdead, hprg, hpol⟩
    cases ep : (stepQ.run o).2.w.nes.nmiPending
    · rfl
    · rw [hpend ep] at hc7; cases hc7
  have hL' : Live S Λ t (j + 1) (stepQ.run o).2 := ⟨hR, hin, hcl', hbad, hq⟩
  have hpcs' : ∀ i, i < j + 1 → pcAt t i ≠ 0x8178 := fun i h => by
    by_cases h' : i < j
    · exact hpcs i h'
    · have : i = j := by omega
      subst this; unfold pcAt; rw [pc_eq hL.rel.1]; exact hpc8
  refine ⟨q, t, fc, hG, hqf, hfc, ?_⟩
  by_cases hpc5 : (stepQ.run o).2.w.nes.pc = idlePC
  · refine Phase.dead (j + 1) ⟨⟨hin, by rw [pc_eq hR.1]; exact hpc5⟩, hcl', hbad, ?_, hR.1, hq⟩ hb' hpc5
    have := hbad; rw [run_succQ] at this ⊢; exact stepQ_I _ this
  · exact Phase.body (j + 1) e _ w' L' (by omega) hb' hpc5 hL' hk' hcy' hpcs'

theorem wait_step (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (p jr R Er : Nat) (hp3 : p ≤ 3) (hjr : 5 ≤ jr) (hW : WaitF p o.w.nes)
    (hpc : o.w.nes.pc = waitPC p) (hL : Live S Λ t (jr + 1 + p) o) (hwr : WaitR fc R m o.w.nes)
    (hcy : CycInv t jr Er) (hclr : clearCost ≤ Er → fc + 2 ≤ R)
    (h90 : ∀ i, jr ≤ i → i ≤ jr + 1 + p → pcAt t i ≠ 0x90CC) (hen : p = 3 → Enables t (jr + 3)) :
    PI S G Λ m (ostep o) := by
  obtain ⟨hhij, hpol3, hnext⟩ := C.H.wait o p hreach hnd (by omega) hW hpc
  have hq : (stepQ.run o).2.hij = false := hhij.trans hL.hij
  obtain ⟨hR, hin, hcl'⟩ :=
    live_adv hL (by rw [hpc]; exact waitPC_idle p hp3) hq hpre hcl
  obtain ⟨hbad, ⟨⟨hreg1, hreg2, _⟩, _⟩, _⟩ := C.run q t (by omega) hG (jr + 1 + p + 1) hin hcl'
  by_cases hp : p < 3
  · have hpol := hpol3 hp
    obtain ⟨hW', hpc'⟩ := hnext hpol
    have emin : min (p + 1) 4 = p + 1 := by omega
    rw [emin] at hW' hpc'
    have hpc'' := hpc' (by omega)
    have hs' := nes_nopoll o hpol
    have hwr' := waitR_step C.H hreach hnd hwr (by rw [hs']; exact hW'.2.2.2.2.2.1)
    rw [hs'] at hwr'
    rw [ostep_nopoll o hpol]
    have e : jr + 1 + (p + 1) = jr + 1 + p + 1 := by omega
    refine ⟨q, t, fc, hG, hqf, hfc, Phase.wait (p + 1) jr R Er (by omega) hjr hW' hpc'' ?_ hwr' hcy hclr ?_ ?_⟩
    · rw [e]; exact ⟨hR, hin, hcl', hbad, hq⟩
    · intro i h1 h2
      by_cases h : i ≤ jr + 1 + p
      · exact h90 i h1 h
      · have : i = jr + 1 + p + 1 := by omega
        subst this; unfold pcAt; rw [pc_eq hR.1, hpc'']; exact waitPC_90 _
    · intro h3
      have hp2 : p = 2 := by omega
      subst hp2
      refine ⟨?_, ?_⟩
      · rw [nmiOn_eq hL.rel.1]; exact (hW.2.2.2.1 (by decide)).1
      · rw [show jr + 3 + 1 = jr + 1 + 2 + 1 by omega, nmiOn_eq hR.1]; exact (hW'.2.2.2.2.1 (by decide)).1
  · have hp3' : p = 3 := by omega
    subst hp3'
    have hk5 : jr + 1 + 3 + 1 = jr + 5 := by omega
    rw [hk5] at hR hin hcl' hbad hreg1 hreg2
    have hEn := hen rfl
    obtain ⟨_, _, hidle⟩ := hreg1 (jr + 3) (by omega) (by omega) hEn
    have hidle' : pcAt t (jr + 5) = idlePC := by
      have := hidle (by omega); rwa [show jr + 3 + 2 = jr + 5 by omega] at this
    have hdone : t.Done (jr + 5) := ⟨hin, hidle'⟩
    have hclears : t.Clears (jr + 5) → fc + 2 ≤ R := fun ⟨ic, hic, hpcic, hyic⟩ => by
      have hic3 : ic < jr + 3 := by
        apply Nat.lt_of_not_le
        intro hge
        by_cases h5 : ic = jr + 5
        · subst h5; exact absurd (hidle'.symm.trans hpcic) (by decide)
        · exact h90 ic (by omega) (by omega) hpcic
      obtain ⟨mm, h1, h2, h3⟩ := hreg2 ic (jr + 3) hic3 (by omega) ⟨hpcic, hyic⟩ hEn
      exact hclr (Nat.le_trans h3 (hcy ic mm h1 (by omega)))
    by_cases hpol : Bus.nmiPolled (stepQ.run o).2 = true
    · exact entry_step C hm hfc hreach hnd hpre hcl hG hqf (jr + 5) hdone hcl' _ hR rfl rfl 3 (by decide)
        (by decide) hW hpc hpol R hwr hclears
    · have hpol' : Bus.nmiPolled (stepQ.run o).2 = false := by simpa using hpol
      obtain ⟨hW4, _⟩ := hnext hpol'
      have hs' := nes_nopoll o hpol'
      have hwr' := waitR_step C.H hreach hnd hwr (by rw [hs']; exact hW4.2.2.2.2.2.1)
      rw [hs'] at hwr'
      rw [ostep_nopoll o hpol']
      have hif : (Mach.run (jr + 5) t).p.regs.p &&& CPU.FI ≠ 0 := by
        have := hbad; rw [show jr + 5 = jr + 4 + 1 by omega, run_succQ] at this ⊢; exact stepQ_I _ this
      exact ⟨q, t, fc, hG, hqf, hfc, Phase.idle (jr + 5) R ⟨hdone, hcl', hbad, hif, hR.1, hq⟩ hW4
        (by rw [← pc_eq hR.1]; exact hidle') hwr' hclears⟩

theorem idle_step' (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (k R : Nat) (hF : Fixed S t k o) (hW : WaitF 4 o.w.nes) (hpc : o.w.nes.pc = idlePC)
    (hwr : WaitR fc R m o.w.nes) (hclr : t.Clears k → fc + 2 ≤ R) :
    PI S G Λ m (ostep o) := by
  obtain ⟨hhij, _, hnext⟩ := C.H.wait o 4 hreach hnd (by decide) hW hpc
  have hq : (stepQ.run o).2.hij = false := hhij.trans hF.hij
  obtain ⟨Z, hRZ, hZ, hZc⟩ := fixed_step hF hW.2.2.1 hpc hq (log_q o hpre)
  by_cases hpol : Bus.nmiPolled (stepQ.run o).2 = true
  · exact entry_step C hm hfc hreach hnd hpre hcl hG hqf k hF.done hF.clean Z hRZ hZ hZc 4 (by decide)
      (by decide) hW hpc hpol R hwr hclr
  · have hpol' : Bus.nmiPolled (stepQ.run o).2 = false := by simpa using hpol
    obtain ⟨hW4, hpc4⟩ := hnext hpol'
    have hs' := nes_nopoll o hpol'
    have hwr' := waitR_step C.H hreach hnd hwr (by rw [hs']; exact hW4.2.2.2.2.2.1)
    rw [hs'] at hwr'
    rw [ostep_nopoll o hpol']
    exact ⟨q, t, fc, hG, hqf, hfc, Phase.idle k R ⟨hF.done, hF.clean, hF.bad, hF.iflag,
      trel_of_fixedZ hRZ.1 hZ hZc, hq⟩ hW4 (hpc4 (by decide)) hwr' hclr⟩

theorem dead_step (C : Ctx S G frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hG : G q t.core) (hqf : 32 + q ≤ fc)
    (hfc : fc ≤ m) (k : Nat) (hF : Fixed S t k o) (hb : BodyOk o.w.nes) (hpc : o.w.nes.pc = idlePC) :
    PI S G Λ m (ostep o) := by
  obtain ⟨hhij, _, _, hrest⟩ := C.H.body o hreach hnd hb
  obtain ⟨hpol, hpend⟩ := hrest (by rw [hpc]; decide) (idle_not_rmw hb.2.2.2.1 hpc)
  have hq : (stepQ.run o).2.hij = false := hhij.trans hF.hij
  obtain ⟨Z, hRZ, hZ, hZc⟩ := fixed_step hF hb.2.2.2.1 hpc hq (log_q o hpre)
  have hrel := trel_of_fixedZ hRZ.1 hZ hZc
  rw [ostep_nopoll o hpol]
  have hc7 : c7 (stepQ.run o).2.w.nes = false := by
    have := hb.1; unfold c7 at this ⊢; rw [hrel.ctrl, ← hF.rel.ctrl]; exact this
  have hb' : BodyOk (stepQ.run o).2.w.nes := by
    obtain ⟨_, hdead, hprg, _⟩ := C.H.body o hreach hnd hb
    refine ⟨hc7, ?_, hdead, hprg, hpol⟩
    cases ep : (stepQ.run o).2.w.nes.nmiPending
    · rfl
    · rw [hpend ep] at hc7; cases hc7
  exact ⟨q, t, fc, hG, hqf, hfc, Phase.dead k ⟨hF.done, hF.clean, hF.bad, hF.iflag, hrel, hq⟩ hb'
    (by rw [← pc_eq hrel, pc_eq hF.rel]; exact hpc)⟩

/-- **One instruction keeps the invariant.** -/
theorem step_pi (C : Ctx S G frames) (hm : m < frames) (hreach : Reach o.w.nes)
    (hnd : o.w.nes.frameDone = false) (hpre : (ostep o).log <+: Λ)
    (hcl : S.okN (CPU.step.run o.w.nes).2 = true) (hI : PI S G Λ m o) :
    PI S G Λ m (ostep o) := by
  obtain ⟨q, t, fc, hG, hqf, hfc, hph⟩ := hI
  cases hph with
  | pro i e E w L hi hp hL hk hcy hpcs =>
    exact pro_step C hm hreach hnd hpre hcl hG hqf hfc i e E w L hi hp hL hk hcy hpcs
  | body j e E w L hj hb hpcI hL hk hcy hpcs =>
    exact body_step C hm hreach hnd hpre hcl hG hqf hfc j e E w L hj hb hpcI hL hk hcy hpcs
  | wait p jr R Er hp3 hjr hW hpc hL hwr hcy hclr h90 hen =>
    exact wait_step C hm hreach hnd hpre hcl hG hqf hfc p jr R Er hp3 hjr hW hpc hL hwr hcy hclr h90 hen
  | idle k R hF hW hpc hwr hclr =>
    exact idle_step' C hm hreach hnd hpre hcl hG hqf hfc k R hF hW hpc hwr hclr
  | dead k hF hb hpc =>
    exact dead_step C hreach hnd hpre hG hqf hfc k hF hb hpc

/-- **A frame boundary keeps the invariant.** -/
theorem frame_pi (b : UInt8) (hd : o.w.nes.frameDone = true) (hI : PI S G Λ m o) :
    PI S G Λ (m + 1) (startO b o) := by
  obtain ⟨q, t, fc, hG, hqf, hfc, hph⟩ := hI
  have hme := meff_start m b hd
  refine ⟨q, t, fc, hG, hqf, by omega, ?_⟩
  have hL : ∀ {j}, Live S Λ t j o → Live S Λ t j (startO b o) := fun hL =>
    ⟨⟨trel_start b hL.rel.1, hL.rel.2⟩, hL.inside, hL.clean, hL.bad, hL.hij⟩
  have hF : ∀ {k}, Fixed S t k o → Fixed S t k (startO b o) := fun hF =>
    ⟨hF.done, hF.clean, hF.bad, hF.iflag, trel_start b hF.rel, hF.hij⟩
  have hW : ∀ {R}, WaitR fc R m o.w.nes → WaitR fc R (m + 1) (startO b o).w.nes := fun {R} hw =>
    ⟨hw.lo, by show R ≤ meff (m + 1) (startFrame b o.w.nes) + 1; rw [hme]; exact hw.hi,
      fun h => hw.inv (by rw [← hme]; exact h)⟩
  have hK : ∀ {e E w L}, Clock fc e E w L m o.w.nes → Clock fc e E w L (m + 1) (startO b o).w.nes :=
    fun hk => ⟨hk.e_lo, hk.sum, hk.lsum, by show meff (m + 1) (startFrame b o.w.nes) = _; rw [hme]; exact hk.frame⟩
  cases hph with
  | pro i e E w L hi hp =>
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.1] at hd; cases hd
  | body j e E w L hj hb hpcI hL' hk hcy hpcs =>
    exact Phase.body j e E w L hj hb hpcI (hL hL') (hK hk) hcy hpcs
  | wait p jr R Er hp3 hjr hW' hpc hL' hwr hcy hclr h90 hen =>
    exact Phase.wait p jr R Er hp3 hjr hW' hpc (hL hL') (hW hwr) hcy hclr h90 hen
  | idle k R hF' hW' hpc hwr hclr =>
    exact Phase.idle k R (hF hF') hW' hpc (hW hwr) hclr
  | dead k hF' hb hpc =>
    exact Phase.dead k (hF hF') hb hpc

/-- At every configuration the NES is related to a `Mach` state with `bad` clear on which the
event does not show. -/
theorem final_pi (C : Ctx S G frames) (hm : m < frames) (hI : PI S G Λ m o) :
    ∃ X : Mach Tape, TRel o X ∧ X.p.bad = false ∧ S.out X.p.ram = false := by
  obtain ⟨q, t, fc, hG, hqf, hfc, hph⟩ := hI
  have live : ∀ {j}, Live S Λ t j o → ∃ X : Mach Tape, TRel o X ∧ X.p.bad = false ∧ S.out X.p.ram = false :=
    fun hL => ⟨_, hL.rel.1, hL.bad, (C.run q t (by omega) hG _ hL.inside hL.clean).2.2⟩
  have fixed : ∀ {k}, Fixed S t k o → ∃ X : Mach Tape, TRel o X ∧ X.p.bad = false ∧ S.out X.p.ram = false :=
    fun hF => ⟨_, hF.rel, hF.bad, (C.run q t (by omega) hG _ hF.done.1 hF.clean).2.2⟩
  cases hph with
  | pro i e E w L hi hp hL => exact live hL
  | body j e E w L hj hb hpcI hL => exact live hL
  | wait p jr R Er hp3 hjr hW hpc hL => exact live hL
  | idle k R hF => exact fixed hF
  | dead k hF => exact fixed hF

end

end Smb.Hardware.Steps

import Smb.Sim.LeafLift

/-!
# Leaf specs whose stack pointer changes

`Spec.check` asks every exit box to have `S = L.s`. The handler's tail (`$8168`→`$8175`/`$8178`) pushes
`$778` before it ends (`pha` at `$816B`), so it ends at `S = L.s - 1`. `Spec.checkS L s'` is `Spec.check` with the
exit stack pointer `s'`; `segOk_of_checkS` is `segOk_of_check` for it (the same proof), and `stage_of_specS` the
staged form (`stage_of_spec2` with the frame at `s'` part of the frame at `L.s`).

`run_dom'` weakens a run's domain by dropping PCs that are not boundaries, so that a segment can be split at a
non-boundary PC.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Hardware Smb.Sim.Leaf Smb.Model.Play

def _root_.Smb.Sim.Leaf.Spec.exitOkS (L : Spec) (s' : UInt8) (b : Box) : Bool :=
  b.s == s' && L.qalts.any fun cs => (L.pre ++ cs).all fun c => (readVS Smb.Slice.rom G0 b c.1).sub c.2

/-- `Spec.check` with exit stack pointer `s'`. -/
def _root_.Smb.Sim.Leaf.Spec.checkS (L : Spec) (s' : UInt8) : Bool :=
  checkM Smb.Slice.rom L.cfg.exitFn L.cfg.protFn G0 L.T && L.cfg.exit == [L.stop] &&
  L.alts.all (fun cs => entryIn G0 L.T (L.entry cs)) && (L.T.at 0x90CC).isEmpty && allBoxes L.T rmwOkBox &&
  allBoxes L.T (fun b => b.pc == L.stop || L.dom.contains b.pc) && !L.dom.contains L.stop &&
  (L.T.at L.stop).all (L.exitOkS s') &&
  L.qalts.all (fun cs => (L.pre ++ cs).all (fun c => decide (c.1 < 0x800))) &&
  decide (L.depth + 2 ≤ L.s.toNat)

theorem segOk_of_checkS (L : Spec) (s' : UInt8) (h : L.checkS s' = true) :
    SegOk (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.Dom L.stop (fun c c' => At L.stop s' c' ∧
      L.Q c.p.ram c'.p.ram ∧ ∀ a < 0x800, L.F a = false → ¬ stackArea L.s (L.depth + 2) a → c'.p.ram a = c.p.ram a) := by
  simp only [Spec.checkS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hex⟩, hent⟩, h90⟩, hrmw⟩, hdomT⟩, hstop⟩, hexits⟩, hpre⟩, -⟩ := h
  rintro δ _ t ⟨hat, hr, ⟨cs, hcs, hp⟩⟩ k hk
  have hexF : ∀ a, L.cfg.exitFn a = (a == L.stop) := by
    intro a; simp only [Config.C.exitFn, hex, List.contains_cons, List.contains_nil, Bool.or_false]
  have hm0 : MInv Smb.Slice.rom L.cfg.protFn G0 t.p.ram L.T t := ⟨hat.code, inv_of_entry (List.all_eq_true.mp hent cs hcs) (entry_holds L hat hr hp)⟩
  have hreg := minv_run hchk rfl rfl t hm0
  have hnx : ∀ j, j ≤ k → ∀ i, i < j → L.cfg.exitFn (Plan.Mach.run i t).p.regs.pc = false := by
    intro j hj i hi
    rw [hexF]; have := hk i (by omega); simp only [pcAt] at this; simpa using this
  have hinv : ∀ j, j ≤ k → MInv Smb.Slice.rom L.cfg.protFn G0 t.p.ram L.T (Plan.Mach.run j t) :=
    fun j hj => (hreg j (hnx j hj)).1
  have hctrl : ∀ j, j ≤ k → (Plan.Mach.run j t).ctrl &&& 0x80 = 0 :=
    fun j hj => nmi_off hat.nmiOff j (hreg j (hnx j hj)).2
  have hbox : ∀ j, j ≤ k → ∃ b ∈ L.T.at (Plan.Mach.run j t).p.regs.pc,
      Holds L.cfg.protFn G0 t.p.ram b (Plan.Mach.run j t).p := fun j hj => (hinv j hj).2
  refine ⟨minv_bad (hinv k (Nat.le_refl _)), fun j hj => ?_, fun hs => ?_⟩
  · obtain ⟨b, hb, hh⟩ := hbox j (Nat.le_of_lt hj)
    have hcode := (hinv j (Nat.le_of_lt hj)).1
    have hok := allBoxes_at hrmw hb
    have hd := allBoxes_at hdomT hb
    have hpc : pcAt t j = b.pc := hh.pc
    refine ⟨⟨by rw [hpc, ← hh.pc]; exact pc_of_box hh hok, ?_, not_rmw_of_box hcode hh hok, ?_⟩, ?_⟩
    · intro e
      have : (Plan.Mach.run j t).p.regs.pc ≠ 0x90CC :=
        minv_pc_ne (hinv j (Nat.le_of_lt hj)) (by simpa using h90)
      exact this e
    · simp only [nmiOn, hctrl (j + 1) hj]; rfl
    · simp only [Spec.Dom]
      simp only [Bool.or_eq_true, beq_iff_eq] at hd
      rcases hd with e | e
      · exact absurd (hpc.trans (e.trans rfl)) (hk j hj)
      · rw [hpc]; exact e
  · obtain ⟨b, hb, hh⟩ := hbox k (Nat.le_refl _)
    have hcode := (hinv k (Nat.le_refl _)).1
    have hpk : (Plan.Mach.run k t).p.regs.pc = L.stop := hs
    rw [hpk] at hb
    have he := List.all_eq_true.mp hexits b hb
    simp only [Spec.exitOkS, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at he
    obtain ⟨hsb, cs', hcs', hcells⟩ := he
    refine ⟨⟨hpk, hcode, hh.bad, hh.i, hctrl k (Nat.le_refl _), hh.sp.trans hsb⟩, ⟨cs', hcs', ?_⟩, ?_⟩
    · intro c hc
      have hlt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpre cs' hcs') c hc)
      exact cell_mem hcode hh hlt (hcells c hc)
    · intro a _ hF hst
      have hprot : L.cfg.protFn a = true := by
        simp only [Spec.F, Bool.and_eq_false_iff, Bool.not_eq_false'] at hF
        rcases hF with e | e
        · exact e
        · exact absurd ((stackB_iff _ _ _).mp (by simpa using e)) hst
      exact hh.frame a hprot

/-- **A checked leaf spec ending at `S = s'`, as a staged segment.** The frame at `s'` is part of the frame at
`L.s`. The precondition may use the frame at `L.s` (a leaf ending in an `rts` names its return address). -/
theorem stage_of_specSF {Inv Inv' : Ram → Prop} (L : Spec) (s' : UInt8) (h : L.checkS s' = true)
    (hm : L.mcellOk = true) (hf : L.frameOut = true) (hd : L.domOut = true) (hr : L.regsTop = true)
    (hsub : ((frameS s').all fun e => (frameS L.s).contains e) = true)
    (hP : ∀ x, Inv x → FrameOk L.s x → L.P x) (hK : LeafKeeps2 Inv Inv' L) (r : Ram) :
    StSeg2 Inv Inv' r L.site L.s r L.stop s' := by
  have hseg := segOk_of_checkS L s' h
  unfold StSeg2 Run
  have hD : ∀ a, L.Dom a = true → dV [L.site, L.stop] a = true := by
    intro a ha
    exact List.all_eq_true.mp hd a (by simpa [Spec.Dom] using ha)
  refine seg_mono (P := Stage Inv r L.site L.s) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := hseg δ t ⟨hp.here, L.R_of_top hr _, hP _ hp.inv hp.frm⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hQ, hfr⟩ := hq e
  refine ⟨hat, fun i hi => ?_, hK _ _ hp.inv hQ hfr, fun e he' => ?_⟩
  · obtain ⟨o1, o2⟩ := L.mcell_out hm (Mcell_lt hi) hi
    rw [hfr i (Mcell_lt hi) o1 o2]
    exact hp.agree i hi
  · have he : e ∈ frameS L.s := by
      have := List.all_eq_true.mp hsub e he'
      simpa using this
    obtain ⟨-, a2, a3⟩ := frameS_above L.s e he
    have hns : ¬ stackArea L.s (L.depth + 2) e.1 := by
      intro ⟨_, h⟩
      omega
    have hlt : e.1 < 0x800 := by
      have : e.1.toNat < 0x200 := a2
      exact UInt16.lt_iff_toNat_lt.mpr (by simp; omega)
    have hF : L.F e.1 = false := by
      have := List.all_eq_true.mp hf e he
      simpa using this
    rw [hfr e.1 hlt hF hns]
    exact hp.frm e he

/-- **A checked leaf spec ending at `S = s'`, as a staged segment.** The frame at `s'` is part of the frame at
`L.s`. -/
theorem stage_of_specS {Inv Inv' : Ram → Prop} (L : Spec) (s' : UInt8) (h : L.checkS s' = true)
    (hm : L.mcellOk = true) (hf : L.frameOut = true) (hd : L.domOut = true) (hr : L.regsTop = true)
    (hsub : ((frameS s').all fun e => (frameS L.s).contains e) = true)
    (hP : LeafPre Inv L) (hK : LeafKeeps2 Inv Inv' L) (r : Ram) : StSeg2 Inv Inv' r L.site L.s r L.stop s' :=
  stage_of_specSF L s' h hm hf hd hr hsub (fun x hx _ => hP x hx) hK r

/-- Weakening a run's domain: every PC of `V` is off the boundaries or in `W`. -/
theorem run_dom' {P Q : Plan.Core → Prop} {V W : List UInt16} {b : UInt16}
    (h : Run P V b Q) (hVW : (V.all fun a => !Bnd a || W.contains a) = true) : Run P W b Q :=
  seg_mono h (fun a ha => by
    simp only [List.all_eq_true] at hVW
    simp only [dV, Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
    rcases ha with h | h
    · exact Or.inl h
    · have := hVW a (List.contains_iff_mem.mp h)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      exact this) (fun _ _ _ h => h)

end Smb.Sim

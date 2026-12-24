import Smb.Hardware.CntStep
import Smb.Hardware.NesCyc
import Smb.Hardware.Hyp
import Smb.Hardware.Glob
import Std.Tactic.BVDecide

/-!
# `HCyc`

Run the instruction on `Cnt Obs`, which counts its bus cycles. Along the run, the observed
NES's ghost count `Obs.n` advances by exactly the count, and the NES's own `cyc` by the count
plus at most 514 a cycle (a sprite DMA inside a read). An invariant kept by every bus primitive
is kept by every instruction (`pres_stepQ`, `pres_nmi`: the inclusion of the subtype is a bus
homomorphism). `TapeSim.stepQ_sim` says `Mach`'s cycles advance as `Obs.n` does. The counts
are small (`Cnt.stepQ_cost`, `Cnt.nmi_cost`), so nothing wraps.
-/
namespace Smb.Hardware.CycHyp
open Smb Smb.Plan

/-! ## Invariants kept by every bus primitive -/

structure Pres {σ : Type} [Bus σ] (P : σ → Prop) : Prop where
  setRegs : ∀ x r, P x → P (Bus.setRegs x r)
  read : ∀ x a, P x → P (Bus.read x a).2
  write : ∀ x a b, P x → P (Bus.write x a b)
  idle : ∀ x, P x → P (Bus.idle x)
  unsupported : ∀ x, P x → P (Bus.unsupported x)
  clearNmiPending : ∀ x, P x → P (Bus.clearNmiPending x)
  setNmiPolled : ∀ x b, P x → P (Bus.setNmiPolled x b)

variable {σ : Type} [Bus σ] {P : σ → Prop}

/-- The machine restricted to an invariant. -/
def subBus (h : Pres P) : Bus {x // P x} where
  regs x := Bus.regs x.1
  setRegs x r := ⟨Bus.setRegs x.1 r, h.setRegs _ _ x.2⟩
  read x a := ((Bus.read x.1 a).1, ⟨(Bus.read x.1 a).2, h.read _ _ x.2⟩)
  write x a b := ⟨Bus.write x.1 a b, h.write _ _ _ x.2⟩
  idle x := ⟨Bus.idle x.1, h.idle _ x.2⟩
  unsupported x := ⟨Bus.unsupported x.1, h.unsupported _ x.2⟩
  nmiPending x := Bus.nmiPending x.1
  clearNmiPending x := ⟨Bus.clearNmiPending x.1, h.clearNmiPending _ x.2⟩
  nmiPolled x := Bus.nmiPolled x.1
  setNmiPolled x b := ⟨Bus.setNmiPolled x.1 b, h.setNmiPolled _ _ x.2⟩

theorem val_hom (h : Pres P) : @Hom.IsHom {x // P x} σ (subBus h) _ Subtype.val := by
  letI := subBus h
  exact { regs := fun _ => rfl, setRegs := fun _ _ => rfl, read := fun _ _ => rfl,
          write := fun _ _ _ => rfl, idle := fun _ => rfl, unsupported := fun _ => rfl,
          nmiPending := fun _ => rfl, clearNmiPending := fun _ => rfl, nmiPolled := fun _ => rfl,
          setNmiPolled := fun _ _ => rfl }

theorem pres_stepQ (h : Pres P) {x : σ} (hx : P x) : P (TapeSim.stepQ.run x).2 := by
  letI := subBus h
  have e := Hom.stepQ_run (val_hom h) ⟨x, hx⟩
  have : (TapeSim.stepQ.run x).2 = (TapeSim.stepQ.run (⟨x, hx⟩ : {x // P x})).2.val := e
  rw [this]; exact (TapeSim.stepQ.run (⟨x, hx⟩ : {x // P x})).2.property

theorem pres_nmi (h : Pres P) {x : σ} (hx : P x) : P (CPU.nmi.run x).2 := by
  letI := subBus h
  have e := Hom.nmi_run (val_hom h) ⟨x, hx⟩
  have : (CPU.nmi.run x).2 = (CPU.nmi.run (⟨x, hx⟩ : {x // P x})).2.val := e
  rw [this]; exact (CPU.nmi.run (⟨x, hx⟩ : {x // P x})).2.property

theorem pres_step (h : Pres P) {x : σ} (hx : P x) : P (CPU.step.run x).2 := by
  rw [step_split]
  have := pres_stepQ h hx
  split
  · exact pres_nmi h this
  · exact this

/-! ## The counting invariant -/

/-- From a start with ghost count `c` and NES cycle `d`: `Obs.n` is `c` plus the count, and the
NES's `cyc` is `d` plus the count plus at most 514 a cycle. -/
def I (c d : UInt64) (x : Cnt Obs) : Prop :=
  x.s.n = c + UInt64.ofNat x.n ∧ ∃ e, e ≤ 514 * x.n ∧ x.s.w.nes.cyc = d + UInt64.ofNat (x.n + e)

theorem ofNat_succ (c : UInt64) (k : Nat) : c + UInt64.ofNat (k + 1) = c + UInt64.ofNat k + 1 := by
  rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl

theorem ofNat_plus (d : UInt64) (k e j : Nat) :
    d + UInt64.ofNat (k + 1 + (e + j)) = d + UInt64.ofNat (k + e) + UInt64.ofNat (j + 1) := by
  rw [show k + 1 + (e + j) = (k + e) + (j + 1) by omega, UInt64.ofNat_add, UInt64.add_assoc]

theorem presI (c d : UInt64) : Pres (I c d) where
  setRegs := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ r ⟨h1, e, he, h2⟩
    exact ⟨h1, e, he, h2⟩
  read := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ a ⟨h1, e, he, h2⟩
    dsimp only at h1 he h2
    refine ⟨?_, ?_⟩
    · show cn + 1 = c + UInt64.ofNat (k + 1)
      rw [h1, ofNat_succ]
    · show ∃ e', e' ≤ 514 * (k + 1) ∧ (NES.rdS n a).2.cyc = d + UInt64.ofNat (k + 1 + e')
      change n.cyc = _ at h2
      rcases NesCyc.rdS n a with r | r | r <;> rw [r, h2]
      · exact ⟨e + 0, by omega, (ofNat_plus d k e 0).symm⟩
      · exact ⟨e + 513, by omega, (ofNat_plus d k e 513).symm⟩
      · exact ⟨e + 514, by omega, (ofNat_plus d k e 514).symm⟩
  write := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ a b ⟨h1, e, he, h2⟩
    dsimp only at h1 he h2
    refine ⟨?_, ?_⟩
    · show cn + 1 = c + UInt64.ofNat (k + 1)
      rw [h1, ofNat_succ]
    · show ∃ e', e' ≤ 514 * (k + 1) ∧ (NES.wrS n a b).cyc = d + UInt64.ofNat (k + 1 + e')
      change n.cyc = _ at h2
      rw [NesCyc.wrS, h2]
      exact ⟨e + 0, by omega, (ofNat_plus d k e 0).symm⟩
  idle := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ ⟨h1, e, he, h2⟩
    dsimp only at h1 he h2
    refine ⟨?_, ?_⟩
    · show cn + 1 = c + UInt64.ofNat (k + 1)
      rw [h1, ofNat_succ]
    · show ∃ e', e' ≤ 514 * (k + 1) ∧ (NES.tickS n).cyc = d + UInt64.ofNat (k + 1 + e')
      change n.cyc = _ at h2
      rw [NesCyc.tickS, h2]
      exact ⟨e + 0, by omega, (ofNat_plus d k e 0).symm⟩
  unsupported := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ ⟨h1, e, he, h2⟩
    exact ⟨h1, e, he, h2⟩
  clearNmiPending := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ ⟨h1, e, he, h2⟩
    exact ⟨h1, e, he, h2⟩
  setNmiPolled := by
    rintro ⟨⟨⟨n, f⟩, log, hij, cn⟩, k⟩ b ⟨h1, e, he, h2⟩
    exact ⟨h1, e, he, h2⟩

theorem addsub (a b : UInt64) : a + b - a = b := by bv_decide

theorem toNat_ofNat_small (k : Nat) (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- **`HCyc`.** -/
theorem hCyc : HCyc := by
  intro o t l suf hr _ _ hq hl ht
  let x0 : Cnt Obs := ⟨o, 0⟩
  have hx0 : x0.n = 0 := rfl
  have hI0 : I o.n o.w.nes.cyc x0 := ⟨by simp [x0], 0, by omega, by simp [x0]⟩
  -- the instruction without the NMI check, and the whole instruction, counted
  have c1 := (Cnt.stepQ_cost (σ := Obs)).h x0
  have hI1 := pres_stepQ (presI _ _) hI0
  have e1 : (TapeSim.stepQ.run x0).2.s = (TapeSim.stepQ.run o).2 := (Hom.stepQ_run Cnt.hom x0).symm
  have e2 : (CPU.step.run x0).2.s = (CPU.step.run o).2 := (Hom.step_run Cnt.hom x0).symm
  have hI2 := pres_step (presI o.n o.w.nes.cyc) hI0
  have c2 : (TapeSim.stepQ.run x0).2.n ≤ (CPU.step.run x0).2.n ∧
      (CPU.step.run x0).2.n ≤ (TapeSim.stepQ.run x0).2.n + 7 := by
    rw [step_split]
    split
    · have := (Cnt.nmi_cost (σ := Obs)).h (TapeSim.stepQ.run x0).2; omega
    · omega
  -- `Mach`
  obtain ⟨_, _, _, hcy⟩ := TapeSim.stepQ_sim.2.2 o t l suf hr (fun _ => hq) hl ht
  have hM : ((TapeSim.stepQ.run t).2.p.cyc - t.p.cyc).toNat = (TapeSim.stepQ.run x0).2.n := by
    rw [hcy, ← e1, hI1.1]
    rw [addsub]
    apply toNat_ofNat_small
    omega
  -- the NES
  obtain ⟨e, he, h2⟩ := hI2.2
  have hN : (CPU.step.run o.w.nes).2 = (CPU.step.run x0).2.s.w.nes := by
    rw [e2, obs_step]; exact ((Boot.WatchSim.step o.w).1).symm
  rw [hN, h2, hM]
  rw [addsub, toNat_ofNat_small]
  · omega
  · omega

end Smb.Hardware.CycHyp

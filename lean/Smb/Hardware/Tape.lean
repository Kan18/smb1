import Smb.Hardware.NesBus
import Smb.Hardware.HomRun
import Smb.Refine
import Smb.Plan.CpuFault
import Smb.Plan.Mach
import Std.Tactic.BVDecide

/-!
# `Mach Tape` follows the NES

A *tape* is a device that answers every read with the next byte of a list. Run on the right
tape, `Mach Tape` has the NES's registers, RAM and PPU register 0 after every instruction, for
as long as the NES takes no NMI, across any number of frame boundaries: the tape already holds
whatever the controller and the PPU returned, including after a new frame's controller byte was
latched. That is why the NES side uses `Mach Tape` and not `Mach NES`.

The NES is observed through `Obs`: the `Watch` wrapper (which records CPU-side faults) plus a log
of every value its reads returned. `Obs` acts on its `Watch` exactly (`obs_hom`), and the right
tape for a stretch of instructions is the stretch of log they append.

`TSim m₁ m₂`: the `Obs` program `m₁` only appends to the log, and from related states, on a tape
that starts with exactly what `m₁` appends, `m₂` returns the same value, ends related, and has
consumed exactly that much tape. Related (`TRel`) means: same registers, RAM, ROM and `ctrl`;
the PPU is past its first pre-render line (so writes to `$2000` take effect); and every CPU-side
fault the wrapper records, or that a pending sprite DMA from page `$40` would record, has set
`p.bad`.

The NMI primitives are not related here: no opcode but `BRK` uses them (`TapeExec*`), and `BRK`
and the end-of-instruction NMI poll are handled in `Smb.Hardware.TapeStep`.
-/
namespace Smb.Hardware
open Smb Smb.Plan

/-- A device that answers each read with the next byte of a list, and zero when it is empty. -/
structure Tape where
  bytes : List UInt8

instance : Device Tape where
  read t _ := (t.bytes.headD 0, ⟨t.bytes.tail⟩)
  write t _ _ := t
  idle t := t

/-- The NES under `Watch`, with the values of all its reads so far, whether an interrupt
sequence has found an NMI pending (`hij`: a `BRK` hijacked by an NMI, or an NMI), and a ghost
count `n` of bus cycles (reads, writes, idles), counted as `Mach` counts its cycles. -/
structure Obs where
  w : Watch
  log : List UInt8
  hij : Bool
  n : UInt64

instance : Bus Obs where
  regs o := Bus.regs o.w
  setRegs o r := ⟨Bus.setRegs o.w r, o.log, o.hij, o.n⟩
  read o a := ((Bus.read o.w a).1, ⟨(Bus.read o.w a).2, o.log ++ [(Bus.read o.w a).1], o.hij, o.n + 1⟩)
  write o a b := ⟨Bus.write o.w a b, o.log, o.hij, o.n + 1⟩
  idle o := ⟨Bus.idle o.w, o.log, o.hij, o.n + 1⟩
  unsupported o := ⟨Bus.unsupported o.w, o.log, o.hij, o.n⟩
  nmiPending o := Bus.nmiPending o.w
  clearNmiPending o := ⟨Bus.clearNmiPending o.w, o.log, o.hij || Bus.nmiPending o.w, o.n⟩
  nmiPolled o := Bus.nmiPolled o.w
  setNmiPolled o b := ⟨Bus.setNmiPolled o.w b, o.log, o.hij, o.n⟩

theorem obs_hom : Hom.IsHom (fun o : Obs => o.w) where
  regs _ := rfl
  setRegs _ _ := rfl
  read _ _ := rfl
  write _ _ _ := rfl
  idle _ := rfl
  unsupported _ := rfl
  nmiPending _ := rfl
  clearNmiPending _ := rfl
  nmiPolled _ := rfl
  setNmiPolled _ _ := rfl

/-- One instruction of `Obs` is one instruction of `Watch`. -/
theorem obs_step (o : Obs) : (CPU.step.run o).2.w = (CPU.step.run o.w).2 :=
  (Hom.step_run obs_hom o).symm

/-! ## The relation -/

structure TRel (o : Obs) (t : Mach Tape) : Prop where
  regs : Bus.regs o.w.nes = t.p.regs
  ram : ∀ i : UInt16, o.w.nes.ram.get! (i &&& 0x7FF).toNat = t.p.ram (i &&& 0x7FF)
  size : o.w.nes.ram.size = 0x800
  prg : ∀ a : UInt16, o.w.nes.prg.get! (a &&& 0x7FFF).toNat = t.p.prg (a &&& 0x7FFF)
  ctrl : o.w.nes.ctrl = t.ctrl
  dead : o.w.nes.dead = 0
  fault : o.w.fault = true → t.p.bad = true
  dma : o.w.nes.dmaPending = true → o.w.nes.dmaPage = 0x40 → t.p.bad = true

/-- `m₂` on `Mach Tape` follows `m₁` on the observed NES. With `strict`, only for runs of `m₁`
that find no NMI pending in an interrupt sequence (so a `BRK` uses its own vector). Both count
the same number of bus cycles. -/
def TSim {α : Type} (strict : Bool) (m₁ : StateM Obs α) (m₂ : StateM (Mach Tape) α) : Prop :=
  (∀ o, ∃ l, (m₁.run o).2.log = o.log ++ l) ∧
  (∀ o, o.hij = true → (m₁.run o).2.hij = true) ∧
  ∀ o t l suf, TRel o t → (strict = true → (m₁.run o).2.hij = false) →
    (m₁.run o).2.log = o.log ++ l → t.dev.bytes = l ++ suf →
    (m₁.run o).1 = (m₂.run t).1 ∧ TRel (m₁.run o).2 (m₂.run t).2 ∧ (m₂.run t).2.dev.bytes = suf ∧
    (m₂.run t).2.p.cyc - t.p.cyc = (m₁.run o).2.n - o.n

namespace TSim

theorem sub_split (a b c : UInt64) : c - a = (c - b) + (b - a) := by bv_decide
theorem sub_zero2 (a b : UInt64) : a - a = b - b := by bv_decide
theorem sub_one2 (a b : UInt64) : (a + 1) - a = (b + 1) - b := by bv_decide

variable {H : Bool}

theorem run_bind {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem bind {α β : Type} {m₁ : StateM Obs α} {m₂ : StateM (Mach Tape) α}
    {f₁ : α → StateM Obs β} {f₂ : α → StateM (Mach Tape) β}
    (hm : TSim H m₁ m₂) (hf : ∀ a, TSim H (f₁ a) (f₂ a)) : TSim H (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨fun o => ?_, fun o h => ?_, fun o t l suf hr hh hl ht => ?_⟩
  · obtain ⟨l₁, h₁⟩ := hm.1 o
    obtain ⟨l₂, h₂⟩ := (hf (m₁.run o).1).1 (m₁.run o).2
    refine ⟨l₁ ++ l₂, ?_⟩
    rw [run_bind, h₂, h₁, List.append_assoc]
  · rw [run_bind]; exact (hf _).2.1 _ (hm.2.1 o h)
  · obtain ⟨l₁, h₁⟩ := hm.1 o
    obtain ⟨l₂, h₂⟩ := (hf (m₁.run o).1).1 (m₁.run o).2
    rw [run_bind, h₂, h₁, List.append_assoc] at hl
    have hl' : l = l₁ ++ l₂ := (List.append_cancel_left hl).symm
    subst hl'
    rw [run_bind] at hh
    have hh1 : H = true → (m₁.run o).2.hij = false := fun hH => by
      cases e : (m₁.run o).2.hij
      · rfl
      · have := (hf (m₁.run o).1).2.1 _ e; rw [hh hH] at this; cases this
    obtain ⟨hv, hr', ht', hc⟩ := hm.2.2 o t l₁ (l₂ ++ suf) hr hh1 h₁ (by rw [ht, List.append_assoc])
    rw [run_bind, run_bind, ← hv]
    obtain ⟨a1, a2, a3, a4⟩ := (hf _).2.2 _ _ l₂ suf hr' hh h₂ ht'
    refine ⟨a1, a2, a3, ?_⟩
    rw [sub_split t.p.cyc (m₂.run t).2.p.cyc, sub_split o.n (m₁.run o).2.n, a4, hc]

theorem ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : StateM Obs α} {a₂ b₂ : StateM (Mach Tape) α}
    (ha : c → TSim H a₁ a₂) (hb : ¬c → TSim H b₁ b₂) : TSim H (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- An operation that does not touch the log, the flag or the tape. -/
theorem quiet {α : Type} {m₁ : StateM Obs α} {m₂ : StateM (Mach Tape) α}
    (hl : ∀ o, (m₁.run o).2.log = o.log ∧ (m₁.run o).2.hij = o.hij) (ht : ∀ t, (m₂.run t).2.dev = t.dev)
    (hc : ∀ o t, (m₂.run t).2.p.cyc - t.p.cyc = (m₁.run o).2.n - o.n)
    (h : ∀ o t, TRel o t → (m₁.run o).1 = (m₂.run t).1 ∧ TRel (m₁.run o).2 (m₂.run t).2) :
    TSim H m₁ m₂ := by
  refine ⟨fun o => ⟨[], by rw [(hl o).1, List.append_nil]⟩, fun o h => by rw [(hl o).2]; exact h,
    fun o t l suf hr _ hl' ht' => ?_⟩
  rw [(hl o).1] at hl'
  have : l = [] := by simpa using hl'
  subst this
  exact ⟨(h o t hr).1, (h o t hr).2, by rw [ht, ht']; rfl, hc o t⟩

theorem pure {α : Type} (a : α) : TSim H (Pure.pure a) (Pure.pure a) :=
  quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_zero2 t.p.cyc o.n) (fun _ _ hr => ⟨rfl, hr⟩)

open CPU

theorem getRegs : TSim H (getRegs (σ := Obs)) (getRegs (σ := Mach Tape)) :=
  quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_zero2 t.p.cyc o.n) (fun _ _ hr => ⟨hr.regs, hr⟩)

theorem modRegs (f : Regs → Regs) : TSim H (modRegs (σ := Obs) f) (modRegs (σ := Mach Tape) f) := by
  refine quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_zero2 t.p.cyc o.n) (fun o t hr => ⟨rfl, ?_⟩)
  exact { regs := by
            show Bus.regs (Bus.setRegs o.w.nes (f (Bus.regs o.w.nes))) = f t.p.regs
            rw [hr.regs]; rfl
          ram := hr.ram, size := hr.size, prg := hr.prg, ctrl := hr.ctrl, dead := hr.dead,
          fault := hr.fault, dma := hr.dma }

theorem idle : TSim H (idle (σ := Obs)) (idle (σ := Mach Tape)) := by
  refine quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_one2 t.p.cyc o.n) (fun o t hr => ⟨rfl, ?_⟩)
  have k := Keep.tickS_f o.w.nes
  have f := Keep.kp_f k.1
  exact { regs := (Keep.kp_regs k.1).trans hr.regs
          ram := by intro i; show (NES.tickS o.w.nes).ram.get! _ = _; rw [f.1]; exact hr.ram i
          size := by show (NES.tickS o.w.nes).ram.size = _; rw [f.1]; exact hr.size
          prg := by intro a; show (NES.tickS o.w.nes).prg.get! _ = _; rw [f.2.1]; exact hr.prg a
          ctrl := by show (NES.tickS o.w.nes).ctrl = _; rw [f.2.2.1]; exact hr.ctrl
          dead := k.2 hr.dead
          fault := hr.fault
          dma := by
            intro h1 h2
            show t.p.bad = true
            exact hr.dma (by rw [← f.2.2.2.1]; exact h1) (by rw [← f.2.2.2.2]; exact h2) }

theorem unsupported : TSim H (unsupported (σ := Obs)) (unsupported (σ := Mach Tape)) := by
  refine quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_zero2 t.p.cyc o.n) (fun o t hr => ⟨rfl, ?_⟩)
  exact { regs := hr.regs, ram := hr.ram, size := hr.size, prg := hr.prg, ctrl := hr.ctrl, dead := hr.dead
          fault := fun _ => rfl, dma := fun _ _ => rfl }

theorem and_7ff_lt (a : UInt16) : (a &&& 0x7FF).toNat < 0x800 := by
  have : (a &&& 0x7FF) < 0x800 := by bv_decide
  exact this

theorem and_idem (i m : UInt16) : (i &&& m) &&& m = i &&& m := by bv_decide

theorem rd (a : UInt16) : TSim H (rd (σ := Obs) a) (rd (σ := Mach Tape) a) := by
  refine ⟨fun o => ⟨[(NES.rdS o.w.nes a).1], rfl⟩, fun o h => h, fun o t l suf hr _ hl ht => ?_⟩
  have hl' : l = [(NES.rdS o.w.nes a).1] := by
    have : (CPU.rd (σ := Obs) a).run o =
        ((Bus.read o.w a).1, ⟨(Bus.read o.w a).2, o.log ++ [(Bus.read o.w a).1], o.hij, o.n + 1⟩) := rfl
    rw [this] at hl
    exact (List.append_cancel_left hl).symm
  subst hl'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Keep.rdS_f o.w.nes a
  have kr : Bus.regs (NES.rdS o.w.nes a).2 = Bus.regs o.w.nes := Keep.rdS_regs _ _
  refine ⟨?_, ?_, ?_, sub_one2 t.p.cyc o.n⟩
  · show (NES.rdS o.w.nes a).1 = (Mach.read t a).1
    simp only [Mach.read, Device.read]
    rw [ht]
    by_cases hra : Plain.readable a = true
    · simp only [hra, cond_true, Plain.memRead]
      by_cases hin : Plain.inRam a = true
      · simp only [hin, cond_true]
        have ha : a < 0x2000 := by simpa [Plain.inRam] using hin
        rw [r7 ha, ← hr.ram a]
      · simp only [hin, cond_false]
        have ha : 0x8000 ≤ a := by
          simp only [Plain.readable, Plain.inRam, Bool.or_eq_true, decide_eq_true_eq] at hra hin
          exact hra.resolve_left hin
        rw [r8 ha, ← hr.prg a]
    · simp only [Bool.not_eq_true] at hra
      simp only [hra, cond_false]
      rfl
  · exact { regs := by show Bus.regs (NES.rdS o.w.nes a).2 = t.p.regs; rw [kr]; exact hr.regs
            ram := by intro i; show (NES.rdS o.w.nes a).2.ram.get! _ = _; rw [r1]; exact hr.ram i
            size := by show (NES.rdS o.w.nes a).2.ram.size = _; rw [r1]; exact hr.size
            prg := by intro b; show (NES.rdS o.w.nes a).2.prg.get! _ = _; rw [r2]; exact hr.prg b
            ctrl := by show (NES.rdS o.w.nes a).2.ctrl = _; rw [r3]; exact hr.ctrl
            dead := r6 hr.dead
            fault := by
              intro h
              show (t.p.bad || a == 0x4015) = true
              change (o.w.fault || a == 0x4015 || (o.w.nes.dmaPending && o.w.nes.dmaPage == 0x40)) = true at h
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
              rcases h with (h | h) | ⟨h1, h2⟩
              · simp [hr.fault h]
              · simp [h]
              · simp [hr.dma h1 h2]
            dma := by
              intro h
              show _ → (t.p.bad || a == 0x4015) = true
              change (NES.rdS o.w.nes a).2.dmaPending = true at h
              rw [r5] at h; cases h }
  · show (Mach.read t a).2.dev.bytes = suf
    simp only [Mach.read, Device.read]
    rw [ht]; rfl

theorem wr (a : UInt16) (b : UInt8) : TSim H (wr (σ := Obs) a b) (wr (σ := Mach Tape) a b) := by
  refine quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_one2 t.p.cyc o.n) (fun o t hr => ⟨rfl, ?_⟩)
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Keep.wrS_f o.w.nes a b hr.dead
  have kr : Bus.regs (NES.wrS o.w.nes a b) = Bus.regs o.w.nes := Keep.wrS_regs _ _ _
  exact { regs := by show Bus.regs (NES.wrS o.w.nes a b) = t.p.regs; rw [kr]; exact hr.regs
          ram := by
            intro i
            show (NES.wrS o.w.nes a b).ram.get! _ = (Mach.write t a b).p.ram _
            rw [w1]
            simp only [Mach.write]
            by_cases ha : a < 0x2000
            · have hin : Plain.inRam a = true := by simpa [Plain.inRam] using ha
              simp only [ha, ↓reduceIte, hin, Bool.true_and]
              by_cases he : i &&& 0x7FF = a &&& 0x7FF
              · simp only [he, beq_self_eq_true, cond_true]
                exact ByteArray.get!_set!_self _ _ _ (by rw [hr.size]; exact and_7ff_lt a)
              · have : ((i &&& 0x7FF) == (a &&& 0x7FF)) = false := by simpa using he
                simp only [this, cond_false]
                rw [ByteArray.get!_set!_ne _ _ _ _ (fun h => he (UInt16.toNat_inj.mp h).symm)]
                exact hr.ram i
            · have hin : Plain.inRam a = false := by simpa [Plain.inRam] using ha
              simp only [ha, ↓reduceIte, hin, Bool.false_and, cond_false]
              exact hr.ram i
          size := by
            show (NES.wrS o.w.nes a b).ram.size = _
            rw [w1]; split
            · rw [ByteArray.size_set!]; exact hr.size
            · exact hr.size
          prg := by intro c; show (NES.wrS o.w.nes a b).prg.get! _ = _; rw [w2]; exact hr.prg c
          ctrl := by
            show (NES.wrS o.w.nes a b).ctrl = (Mach.write t a b).ctrl
            rw [w3]
            simp only [Mach.write, Mach.isCtrl]
            by_cases h : 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0
            · rw [if_pos h]
              have : (decide (0x2000 ≤ a) && decide (a < 0x4000) && a &&& 7 == 0) = true := by simp [h]
              rw [this]; rfl
            · rw [if_neg h]
              have : (decide (0x2000 ≤ a) && decide (a < 0x4000) && a &&& 7 == 0) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
                by_cases h1 : 0x2000 ≤ a
                · by_cases h2 : a < 0x4000
                  · exact Or.inr (fun h3 => h ⟨h1, h2, h3⟩)
                  · exact Or.inl (Or.inr h2)
                · exact Or.inl (Or.inl h1)
              rw [this]
              exact hr.ctrl
          dead := w6
          fault := by
            intro h
            show (t.p.bad || (a == 0x4015 && b &&& 0x10 != 0) || (a == 0x4014 && b == 0x40)) = true
            change (o.w.fault || (a == 0x4015 && b &&& 0x10 != 0)) = true at h
            simp only [Bool.or_eq_true] at h
            rcases h with h | h
            · simp [hr.fault h]
            · simp [h]
          dma := by
            intro h1 h2
            show (t.p.bad || (a == 0x4015 && b &&& 0x10 != 0) || (a == 0x4014 && b == 0x40)) = true
            change (NES.wrS o.w.nes a b).dmaPending = true at h1
            change (NES.wrS o.w.nes a b).dmaPage = 0x40 at h2
            rw [w4] at h1; rw [w5] at h2
            by_cases ha : a = 0x4014
            · simp only [ha, ↓reduceIte] at h2
              simp [ha, h2]
            · simp only [ha, ↓reduceIte] at h1 h2
              simp [hr.dma h1 h2] }

/-- Like `TSim`, but the two return values may differ. Used for the NMI poll a taken branch
reads (`CPU.branch`), whose value only ever goes back into `setNmiPolled`. -/
def Any {α : Type} (m₁ : StateM Obs α) (m₂ : StateM (Mach Tape) α) : Prop :=
  (∀ o, (m₁.run o).2.log = o.log ∧ (m₁.run o).2.hij = o.hij ∧ (m₁.run o).2.n = o.n) ∧ (∀ t, (m₂.run t).2 = t) ∧
  ∀ o t, TRel o t → TRel (m₁.run o).2 t

theorem bind_any {α β : Type} {m₁ : StateM Obs α} {m₂ : StateM (Mach Tape) α}
    {f₁ : α → StateM Obs β} {f₂ : α → StateM (Mach Tape) β}
    (hm : Any m₁ m₂) (hf : ∀ a b, TSim H (f₁ a) (f₂ b)) : TSim H (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨fun o => ?_, fun o h => ?_, fun o t l suf hr hh hl ht => ?_⟩
  · obtain ⟨l₂, h₂⟩ := (hf (m₁.run o).1 (m₁.run o).1).1 (m₁.run o).2
    exact ⟨l₂, by rw [run_bind, h₂, (hm.1 o).1]⟩
  · rw [run_bind]; exact (hf _ (m₁.run o).1).2.1 _ (by rw [(hm.1 o).2.1]; exact h)
  · rw [run_bind] at hl hh ⊢
    rw [run_bind, hm.2.1 t]
    have := (hf (m₁.run o).1 (m₂.run t).1).2.2 (m₁.run o).2 t l suf (hm.2.2 o t hr) hh
      (by rw [(hm.1 o).1]; exact hl) ht
    rw [(hm.1 o).2.2] at this
    exact this

theorem nmiPolled_any : Any (CPU.nmiPolled (σ := Obs)) (CPU.nmiPolled (σ := Mach Tape)) :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ hr => hr⟩

theorem nmiPending_any : Any (CPU.nmiPending (σ := Obs)) (CPU.nmiPending (σ := Mach Tape)) :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ hr => hr⟩

theorem setNmiPolled (b₁ b₂ : Bool) :
    TSim H (CPU.setNmiPolled (σ := Obs) b₁) (CPU.setNmiPolled (σ := Mach Tape) b₂) :=
  quiet (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun o t => sub_zero2 t.p.cyc o.n) (fun _ _ hr =>
    ⟨rfl, { regs := hr.regs, ram := hr.ram, size := hr.size, prg := hr.prg, ctrl := hr.ctrl,
            dead := hr.dead, fault := hr.fault, dma := hr.dma }⟩)

/-- The NMI check of an interrupt sequence: under `strict`, it found nothing pending, so the two
machines agree on its value. -/
theorem pend_clear {β : Type} {g₁ : Bool → StateM Obs β} {g₂ : Bool → StateM (Mach Tape) β}
    (hg : ∀ p, TSim true (g₁ p) (g₂ p)) :
    TSim true (CPU.nmiPending >>= fun p => CPU.clearNmiPending >>= fun _ => g₁ p)
      (CPU.nmiPending >>= fun p => CPU.clearNmiPending >>= fun _ => g₂ p) := by
  refine ⟨fun o => ?_, fun o h => ?_, fun o t l suf hr hh hl ht => ?_⟩
  · exact (hg _).1 _
  · exact (hg _).2.1 _ (by show (o.hij || _) = true; rw [h]; rfl)
  · have hp : Bus.nmiPending o.w = false := by
      cases e : Bus.nmiPending o.w
      · rfl
      · have := (hg true).2.1 ⟨Bus.clearNmiPending o.w, o.log, o.hij || Bus.nmiPending o.w, o.n⟩
          (by rw [e, Bool.or_true])
        have h2 : (StateT.run (g₁ (Bus.nmiPending o.w))
            ⟨Bus.clearNmiPending o.w, o.log, o.hij || Bus.nmiPending o.w, o.n⟩).2.hij = false := hh rfl
        rw [e] at h2 this; rw [h2] at this; cases this
    have e1 : (CPU.nmiPending >>= fun p => CPU.clearNmiPending >>= fun _ => g₁ p).run o =
        (g₁ false).run ⟨Bus.clearNmiPending o.w, o.log, o.hij, o.n⟩ := by
      show (g₁ (Bus.nmiPending o.w)).run ⟨Bus.clearNmiPending o.w, o.log, o.hij || Bus.nmiPending o.w, o.n⟩ = _
      rw [hp, Bool.or_false]
    have e2 : (CPU.nmiPending >>= fun p => CPU.clearNmiPending >>= fun _ => g₂ p).run t = (g₂ false).run t := rfl
    rw [e1] at hh hl ⊢
    rw [e2]
    exact (hg false).2.2 _ t l suf
      { regs := hr.regs, ram := hr.ram, size := hr.size, prg := hr.prg, ctrl := hr.ctrl,
        dead := hr.dead, fault := hr.fault, dma := hr.dma } hh hl ht

/-- Clearing the pending NMI, outside `strict`. -/
theorem clearNmiPending :
    TSim false (CPU.clearNmiPending (σ := Obs)) (CPU.clearNmiPending (σ := Mach Tape)) := by
  refine ⟨fun o => ⟨[], by simp [StateT.run]; rfl⟩, fun o h => by
    show (o.hij || _) = true; rw [h]; rfl, fun o t l suf hr _ hl ht => ?_⟩
  have : l = [] := by
    have e : (CPU.clearNmiPending (σ := Obs)).run o = ((), ⟨Bus.clearNmiPending o.w, o.log, o.hij || Bus.nmiPending o.w, o.n⟩) := rfl
    rw [e] at hl; simpa using hl
  subst this
  refine ⟨rfl, ?_, by show t.dev.bytes = suf; simpa using ht, sub_zero2 t.p.cyc o.n⟩
  exact { regs := hr.regs, ram := hr.ram, size := hr.size, prg := hr.prg, ctrl := hr.ctrl,
          dead := hr.dead, fault := hr.fault, dma := hr.dma }

end TSim

/-- The CPU definitions above the bus primitives (as in `Smb.Refine`). -/
syntax "tsim_unfold" : tactic
macro_rules
  | `(tactic| tsim_unfold) => `(tactic|
      simp (config := {decide := true}) only [CPU.exec, CPU.setNZ, CPU.flag, CPU.setA, CPU.setX,
        CPU.setY, CPU.fetch, CPU.fetch16, CPU.dummyPc, CPU.dummyStack, CPU.dummyRdIf, CPU.push, CPU.pull, CPU.aZp,
        CPU.aZpX, CPU.aZpY, CPU.aAbs, CPU.aAbsI, CPU.aAbsX, CPU.aAbsY, CPU.aIndX, CPU.aIndY, CPU.adc,
        CPU.cmp, CPU.branch, CPU.shiftOp, CPU.rmw, CPU.interrupt, CPU.nmi, CPU.ld, CPU.st,
        CPU.aluOperand, CPU.isAlu, CPU.alu, ↓reduceIte])

syntax "tsim_tac" : tactic
macro_rules
  | `(tactic| tsim_tac) => `(tactic| (
      tsim_unfold
      repeat' (first
        | with_reducible exact TSim.getRegs | with_reducible exact TSim.modRegs _
        | with_reducible exact TSim.rd _ | with_reducible exact TSim.wr _ _
        | with_reducible exact TSim.idle | with_reducible exact TSim.unsupported
        | with_reducible exact TSim.pure _
        | with_reducible exact TSim.setNmiPolled _ _
        | with_reducible exact TSim.clearNmiPending
        | with_reducible refine TSim.pend_clear (fun _ => ?_)
        | with_reducible refine TSim.bind_any TSim.nmiPending_any (fun _ _ => ?_)
        | with_reducible refine TSim.bind_any TSim.nmiPolled_any (fun _ _ => ?_)
        | with_reducible refine TSim.bind ?_ (fun _ => ?_)
        | with_reducible refine TSim.ite (fun _ => ?_) (fun _ => ?_)
        | split
        | dsimp only)))

end Smb.Hardware

import Smb.Hardware.BodyRun
import Smb.Hardware.Hyp

/-!
# Fixed code: an instruction as a chain of bus cycles

`Tr v0 ks r h o`: the invariant holds, the view went from `v0` through the cycle kinds `ks`
(`Ppu.Chain`), the registers are `r`, the hijack flag is `h`, the ROM is the game's, no sprite
DMA is latched and `dead = 0`. Each bus primitive extends `ks` by its kind; a read of ROM also
gives its byte. Running an instruction at a known address on the game's ROM thus yields the
exact list of its cycle kinds, and facts about the view follow cycle by cycle (`FixTV`).
-/
namespace Smb.Hardware.FixRun
open Smb Ppu BodyRun

def Tr (v0 : TV) (ks : List Kind) (r : Regs) (h : Bool) (o : Obs) : Prop :=
  PpuOk o.w.nes ∧ Chain ks v0 (tv o.w.nes) ∧ Bus.regs o.w.nes = r ∧ o.hij = h ∧
  o.w.nes.prg = Smb.prg ∧ o.w.nes.dmaPending = false ∧ o.w.nes.dead = 0

theorem mono {α : Type} {m : StateM Obs α} {Pre Pre' Post Post' : Obs → Prop} (hm : Run m Pre Post)
    (h1 : ∀ x, Pre' x → Pre x) (h2 : ∀ x, Post x → Post' x) : Run m Pre' Post' :=
  ⟨fun x hx => h2 _ (hm.h x (h1 x hx))⟩

theorem pre_fact {α : Type} {m : StateM Obs α} {c : Prop} {Pre Post : Obs → Prop} (hm : c → Run m Pre Post) :
    Run m (fun o => c ∧ Pre o) Post :=
  ⟨fun x hx => (hm hx.1).h x hx.2⟩

theorem snoc {ks : List Kind} {v0 v v' : TV} {k : Kind} (h : Chain ks v0 v) (hk : CycK k v v') :
    Chain (ks ++ [k]) v0 v' :=
  chain_append h (Chain.cons hk (Chain.nil _))

variable {v0 : TV} {ks : List Kind} {r : Regs} {h : Bool}

theorem rd {β : Type} (a : UInt16) {f : UInt8 → StateM Obs β} {Post : Obs → Prop}
    (hf : ∀ b, Run (f b) (Tr v0 (ks ++ [.read a]) r h) Post) : Run (CPU.rd a >>= f) (Tr v0 ks r h) Post := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  have e : (CPU.rd a >>= f).run ⟨⟨n, fl⟩, log, hij, cn⟩ = (f (NES.rdS n a).1).run
      (Bus.read (⟨⟨n, fl⟩, log, hij, cn⟩ : Obs) a).2 := rfl
  rw [e]
  apply (hf _).h
  obtain ⟨_, r2, _, _, r5, r6, _⟩ := Keep.rdS_f n a
  obtain ⟨ok', cy⟩ := all_holds.read n a ok hd
  exact ⟨ok', snoc ch cy, (Keep.rdS_regs n a).trans hr, hh, r2.trans hp, r5, r6 hdd⟩

theorem rdR {β : Type} (a : UInt16) (ha : 0x8000 ≤ a) {f : UInt8 → StateM Obs β} {Post : Obs → Prop}
    (hf : Run (f (Smb.prg.get! (a &&& 0x7FFF).toNat)) (Tr v0 (ks ++ [.read a]) r h) Post) :
    Run (CPU.rd a >>= f) (Tr v0 ks r h) Post := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  have e : (CPU.rd a >>= f).run ⟨⟨n, fl⟩, log, hij, cn⟩ = (f (NES.rdS n a).1).run
      (Bus.read (⟨⟨n, fl⟩, log, hij, cn⟩ : Obs) a).2 := rfl
  obtain ⟨_, r2, _, _, r5, r6, _, r8⟩ := Keep.rdS_f n a
  rw [e, r8 ha, hp]
  apply (hf).h
  obtain ⟨ok', cy⟩ := all_holds.read n a ok hd
  exact ⟨ok', snoc ch cy, (Keep.rdS_regs n a).trans hr, hh, r2.trans hp, r5, r6 hdd⟩

theorem wr (a : UInt16) (b : UInt8) (ha : a ≠ 0x4014) :
    Run (CPU.wr (σ := Obs) a b) (Tr v0 ks r h) (Tr v0 (ks ++ [.write a b]) r h) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  obtain ⟨_, w2, _, w4, _, w6⟩ := Keep.wrS_f n a b hdd
  obtain ⟨ok', cy⟩ := all_holds.write n a b ok
  refine ⟨ok', snoc ch cy, (Keep.wrS_regs n a b).trans hr, hh, w2.trans hp, ?_, w6⟩
  show (NES.wrS n a b).dmaPending = false
  rw [w4, if_neg ha]; exact hd

theorem idle : Run (CPU.idle (σ := Obs)) (Tr v0 ks r h) (Tr v0 (ks ++ [.idle]) r h) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  have k := Keep.tickS_f n
  have kf := Keep.kp_f k.1
  obtain ⟨ok', cy⟩ := all_holds.tick n ok
  exact ⟨ok', snoc ch cy, (Keep.kp_regs k.1).trans hr, hh, kf.2.1.trans hp, kf.2.2.2.1.trans hd, k.2 hdd⟩

theorem getRegs {β : Type} {f : Regs → StateM Obs β} {Post : Obs → Prop}
    (hf : Run (f r) (Tr v0 ks r h) Post) : Run (CPU.getRegs >>= f) (Tr v0 ks r h) Post :=
  ⟨fun x hx => by
    have e : (CPU.getRegs >>= f).run x = (f (Bus.regs x.w.nes)).run x := rfl
    have hr : Bus.regs x.w.nes = r := hx.2.2.1
    rw [e, hr]; exact hf.h x hx⟩

theorem modRegs (g : Regs → Regs) : Run (CPU.modRegs (σ := Obs) g) (Tr v0 ks r h) (Tr v0 ks (g r) h) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  obtain ⟨⟨o1, o2⟩, _⟩ := all_holds.free n (g (Bus.regs n)) false 0 ok
  dsimp only at hr
  refine ⟨o1, by show Chain ks v0 (tv (Bus.setRegs n (g (Bus.regs n)))); rw [o2]; exact ch, ?_, hh, hp, hd, hdd⟩
  show Bus.regs (Bus.setRegs n (g (Bus.regs n))) = g r
  rw [hr]; rfl

theorem unsupported : Run (CPU.unsupported (σ := Obs)) (Tr v0 ks r h) (Tr v0 ks r h) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  obtain ⟨_, ⟨o1, o2⟩, _⟩ := all_holds.free n (Bus.regs n) false 0 ok
  exact ⟨o1, by show Chain ks v0 (tv (Bus.unsupported n)); rw [o2]; exact ch, hr, hh, hp, hd, hdd⟩

theorem pending {β : Type} {f : Bool → StateM Obs β} {Post : Obs → Prop}
    (hf : ∀ b, Run (f b) (Tr v0 ks r h) Post) : Run (CPU.nmiPending >>= f) (Tr v0 ks r h) Post :=
  ⟨fun x hx => (hf _).h x hx⟩

/-- Clearing the pending NMI starts a new chain from the cleared view. -/
theorem clear : Run (CPU.clearNmiPending (σ := Obs)) (Tr v0 ks r h)
    (fun o => ∃ v1 h', Chain ks v0 v1 ∧ Tr { v1 with nmiPending := false } [] r h' o) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ch, hr, hh, hp, hd, hdd⟩ => ?_⟩
  obtain ⟨_, _, ⟨o1, o2⟩, _⟩ := all_holds.free n (Bus.regs n) false 0 ok
  refine ⟨tv n, _, ch, o1, ?_, hr, rfl, hp, hd, hdd⟩
  show Chain [] _ (tv (Bus.clearNmiPending n)); rw [o2]; exact Chain.nil _

/-- The tail of `stepQ`. -/
theorem tail : Run (do if (← CPU.getRegs (σ := Obs)).p &&& CPU.FI == 0 then CPU.unsupported)
    (Tr v0 ks r h) (Tr v0 ks r h) :=
  getRegs (Run.ite unsupported (Run.pure _))

theorem ex {α γ : Type} {m : StateM Obs α} {P : γ → Obs → Prop} {Post : Obs → Prop}
    (h : ∀ c, Run m (P c) Post) : Run m (fun o => ∃ c, P c o) Post :=
  ⟨fun x ⟨c, hc⟩ => (h c).h x hc⟩

/-! ## The first read of an instruction, with a sprite DMA possibly latched -/

def TrD (v : TV) (r : Regs) (h : Bool) (o : Obs) : Prop :=
  PpuOk o.w.nes ∧ tv o.w.nes = v ∧ Bus.regs o.w.nes = r ∧ o.hij = h ∧ o.w.nes.prg = Smb.prg ∧ o.w.nes.dead = 0

theorem getRegsD {v : TV} {β : Type} {f : Regs → StateM Obs β} {Post : Obs → Prop}
    (hf : Run (f r) (TrD v r h) Post) : Run (CPU.getRegs >>= f) (TrD v r h) Post :=
  ⟨fun x hx => by
    have e : (CPU.getRegs >>= f).run x = (f (Bus.regs x.w.nes)).run x := rfl
    have hr : Bus.regs x.w.nes = r := hx.2.2.1
    rw [e, hr]; exact hf.h x hx⟩

theorem modRegsD {v : TV} (g : Regs → Regs) : Run (CPU.modRegs (σ := Obs) g) (TrD v r h) (TrD v (g r) h) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ht, hr, hh, hp, hdd⟩ => ?_⟩
  obtain ⟨⟨o1, o2⟩, _⟩ := all_holds.free n (g (Bus.regs n)) false 0 ok
  dsimp only at hr ht
  refine ⟨o1, by show tv (Bus.setRegs n (g (Bus.regs n))) = v; rw [o2]; exact ht, ?_, hh, hp, hdd⟩
  show Bus.regs (Bus.setRegs n (g (Bus.regs n))) = g r
  rw [hr]; rfl

theorem rdD {v : TV} {β : Type} (a : UInt16) (ha : 0x8000 ≤ a) {f : UInt8 → StateM Obs β} {Post : Obs → Prop}
    (hf : ∀ v0 l, (v0 = v ∨ v0 = { v with dmaPending := false }) → (∀ k ∈ l, DmaKind a v.dmaPage k) →
      l.length ≤ 515 → Run (f (Smb.prg.get! (a &&& 0x7FFF).toNat)) (Tr v0 l r h) Post) :
    Run (CPU.rd a >>= f) (TrD v r h) Post := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, ht, hr, hh, hp, hdd⟩ => ?_⟩
  have e : (CPU.rd a >>= f).run ⟨⟨n, fl⟩, log, hij, cn⟩ = (f (NES.rdS n a).1).run
      (Bus.read (⟨⟨n, fl⟩, log, hij, cn⟩ : Obs) a).2 := rfl
  obtain ⟨_, r2, _, _, r5, r6, _, r8⟩ := Keep.rdS_f n a
  dsimp only at ht hr hh hp hdd
  rw [e, r8 ha, hp]
  cases hd : n.dmaPending
  · obtain ⟨ok', cy⟩ := all_holds.read n a ok hd
    refine (hf v [.read a] (Or.inl rfl) ?_ (by simp)).h _ ⟨ok', ?_, (Keep.rdS_regs n a).trans hr, hh, r2.trans hp, r5, r6 hdd⟩
    · intro k hk; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk; exact Or.inl hk
    · rw [← ht]; exact Chain.cons cy (Chain.nil _)
  · obtain ⟨ok', l, hl, hk, hc⟩ := all_holds.readDma n a ok hd
    have hl' : l.length ≤ 515 := by rw [hl]; unfold dmaLen; split <;> omega
    refine (hf { v with dmaPending := false } l (Or.inr rfl) (by rw [← ht]; exact hk) hl').h _
      ⟨ok', ?_, (Keep.rdS_regs n a).trans hr, hh, r2.trans hp, r5, r6 hdd⟩
    rw [← ht]; exact hc

end Smb.Hardware.FixRun

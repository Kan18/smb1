import Smb.Routine.UnmodelledSticky
import Smb.Plan.CpuFault

/-!
# `Watch` does not disturb the NES, and its fault implies `unmodelled`

`Smb.Plan.Watch` runs the NES under a wrapper that records the CPU-side guards. Here:

* the wrapper's NES component is exactly the plain NES run, and
* whenever the wrapper records a fault, the NES's sticky `unmodelled` flag is set too.

So `(NES.runFrames inputs initial).unmodelled = false → cpuFault inputs = false`
(`cpuFault_of_unmodelled`), and `Watch.runFrames` from `⟨s, false⟩` is `⟨NES.runFrames .. s, _⟩`.

The proof is a simulation `WSim` between the two `Bus` instances, in the style of
`Routine/TaintNes`'s `TSim` and `Routine/UnmodelledSticky`'s `UF`: primitives first, then every
opcode by the same tactic (`Smb.Boot.WatchExec0..3`), then `CPU.step`, frames and runs. The
three trigger cases each need a fact about the NES:

* a read of `$4015` sets `unmodelled` (`readCycle_4015`);
* a pending sprite DMA from page `$40` reads `$4015` (`oamDma_page40`);
* a write of `$4015` with bit 4 set sets `unmodelled` (`wrS_4015`).
-/
namespace Smb.Boot.WatchSim
open Smb Smb.NES Smb.Plan Smb.Routine.PpuFrame

/-! ## `dmaPage` is kept by every bus cycle except a `$4014` write -/
namespace DP

theorem sched_go (n : Nat) (y : NES) : (sched.go n y).dmaPage = y.dmaPage := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [sched.go]
    split
    · rfl
    · split
      · rfl
      · exact ih _

theorem sched (y : NES) : (NES.sched y).dmaPage = y.dmaPage := sched_go 9 y

theorem fetchSprite0 (s : NES) : (NES.fetchSprite0 s).dmaPage = s.dmaPage := by
  unfold NES.fetchSprite0; dsimp only
  repeat' split
  all_goals rfl

theorem handleEv (s : NES) : (NES.handleEv s).dmaPage = s.dmaPage := by
  unfold NES.handleEv; dsimp only
  repeat' split
  all_goals (try rw [sched])
  all_goals (try rw [fetchSprite0])
  all_goals rfl

theorem ppuEvents_go (n : Nat) (s : NES) : (ppuEvents.go n s).dmaPage = s.dmaPage := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ppuEvents.go]
    split
    · rw [ih, handleEv]
    · rfl

theorem advancePpu (s : NES) (d : UInt32) : (NES.advancePpu s d).dmaPage = s.dmaPage := by
  simp only [NES.advancePpu, ppuEvents]
  split
  · rw [ppuEvents_go]
  · rfl

theorem beginCycle (s : NES) : (NES.beginCycle s).dmaPage = s.dmaPage := by
  unfold NES.beginCycle; dsimp only
  split <;> rw [advancePpu]

theorem endCycle (s : NES) : (NES.endCycle s).dmaPage = s.dmaPage := by
  unfold NES.endCycle; dsimp only
  rw [advancePpu, advancePpu]

theorem ppuRegRead (s : NES) (a : UInt16) : (NES.ppuRegRead s a).2.dmaPage = s.dmaPage := by
  unfold NES.ppuRegRead ioDecay; dsimp only
  split <;> rfl

theorem readCycle (s : NES) (a : UInt16) : (NES.readCycle s a).2.dmaPage = s.dmaPage := by
  have hb := beginCycle s
  unfold NES.readCycle; dsimp only
  split
  all_goals
    simp only [endCycle]
    split
    · exact hb
    · split
      · rw [ppuRegRead, hb]
      · split
        · exact hb
        · split
          · exact hb
          · exact hb

theorem ppuMemWrite (x : NES) (a : UInt16) (b : UInt8) : (NES.ppuMemWrite x a b).dmaPage = x.dmaPage := by
  unfold NES.ppuMemWrite
  dsimp only
  repeat' first | rfl | split

theorem ppuRegWrite (y : NES) (a : UInt16) (b : UInt8) : (NES.ppuRegWrite y a b).dmaPage = y.dmaPage := by
  unfold NES.ppuRegWrite
  simp only [apply_ite NES.dmaPage, ppuMemWrite, sched, setOam, ite_self]

end DP

/-! ## The three triggers set `unmodelled` -/

theorem readCycle_4015 (s : NES) : (readCycle s 0x4015).2.unmodelled = true := by
  unfold readCycle
  simp only [show ¬ ((0x4015 : UInt16) < 0x2000) from by decide,
    show ¬ ((0x4015 : UInt16) < 0x4000) from by decide,
    show ¬ ((0x4015 : UInt16) ≥ 0x8000) from by decide, ↓reduceIte]
  simp only [show ((0x4015 : UInt16) == 0x4016 || (0x4015 : UInt16) == 0x4017) = false from by decide,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_true]
  split
  · rename_i h; exact absurd h (by decide)
  · exact end_mono _ rfl

theorem dmaStep_mono (s : NES) (a : UInt16) (h : (readCycle s a).2.unmodelled = true) :
    (endCycle { ppuRegWrite (beginCycle (readCycle s a).2) 0x2004 (readCycle s a).1 with
      bus := (readCycle s a).1, padRead := 0 }).unmodelled = true :=
  end_mono _ (reg1_unm _ _ _ (begin_mono _ h))

theorem oamDma_go_page40 : ∀ (n : Nat) (i : UInt16) (s : NES), s.dmaPage = 0x40 →
    i.toNat ≤ 0x15 → 0x15 < i.toNat + n → (oamDma.go n i s).unmodelled = true := by
  intro n
  induction n with
  | zero => intro i s _ h1 h2; omega
  | succ n ih =>
    intro i s hp h1 h2
    simp only [oamDma.go]
    by_cases hi : i.toNat = 0x15
    · have he : (s.dmaPage.toUInt16 <<< 8) ||| i = 0x4015 := by
        have : i = 0x15 := UInt16.toNat_inj.mp (by simpa using hi)
        rw [hp, this]; decide
      apply dmago_mono
      rw [he]
      exact dmaStep_mono _ _ (readCycle_4015 s)
    · apply ih
      · rw [DP.endCycle, DP.ppuRegWrite, DP.beginCycle, DP.readCycle, hp]
      · have : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt16.toNat_add]; simp; omega
        omega
      · have : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt16.toNat_add]; simp; omega
        omega

theorem oamDma_page40 (s : NES) (a : UInt16) (hp : s.dmaPage = 0x40) :
    (rdS { s with dmaPending := true } a).2.unmodelled = true := by
  unfold rdS
  simp only [↓reduceIte]
  apply read_mono
  unfold oamDma
  dsimp only
  apply oamDma_go_page40 256 0
  · split
    · rw [DP.readCycle, DP.readCycle]; exact hp
    · rw [DP.readCycle]; exact hp
  · decide
  · decide

theorem wrS_4015 (s : NES) (b : UInt8) (hb : b &&& 0x10 != 0) : (wrS s 0x4015 b).unmodelled = true := by
  unfold wrS
  apply end_mono
  simp only [show ¬ ((0x4015 : UInt16) < 0x2000) from by decide,
    show ¬ ((0x4015 : UInt16) < 0x4000) from by decide, ↓reduceIte,
    show ((0x4015 : UInt16) == 0x4014) = false from by decide,
    show ((0x4015 : UInt16) == 0x4016) = false from by decide, Bool.false_eq_true, beq_self_eq_true,
    hb, Bool.and_self]

/-! ## The simulation -/

/-- `m₂` on the wrapper does what `m₁` does on its NES, and keeps "a recorded fault means the NES
flag is set". `m₁` keeps the flag set (`UF`). -/
def WSim {α : Type} (m₁ : StateM NES α) (m₂ : StateM Watch α) : Prop :=
  UF m₁ ∧ ∀ w : Watch, (m₂.run w).1 = (m₁.run w.nes).1 ∧ (m₂.run w).2.nes = (m₁.run w.nes).2 ∧
    ((m₂.run w).2.fault = true → w.fault = true ∨ (m₁.run w.nes).2.unmodelled = true)

namespace WSim

theorem run_bind {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem uf_mono {α : Type} {m : StateM NES α} (h : UF m) (x : NES) (hx : x.unmodelled = true) :
    (m.run x).2.unmodelled = true := by
  cases hu : (m.run x).2.unmodelled with
  | true => rfl
  | false => rw [h x hu] at hx; cases hx

theorem pure {α : Type} (a : α) : WSim (Pure.pure a) (Pure.pure a) :=
  ⟨Sticky.pure a, fun _ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem bind {α β : Type} {m₁ : StateM NES α} {m₂ : StateM Watch α}
    {f₁ : α → StateM NES β} {f₂ : α → StateM Watch β}
    (hm : WSim m₁ m₂) (hf : ∀ a, WSim (f₁ a) (f₂ a)) : WSim (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨Sticky.bind hm.1 (fun a => (hf a).1), fun w => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm.2 w
  obtain ⟨g1, g2, g3⟩ := (hf (m₁.run w.nes).1).2 (m₂.run w).2
  rw [run_bind, run_bind, h1]
  rw [h2] at g1 g2 g3
  refine ⟨g1, g2, fun hf' => ?_⟩
  rcases g3 hf' with h | h
  · rcases h3 h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (uf_mono (hf _).1 _ h')
  · exact Or.inr h

theorem ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : StateM NES α} {a₂ b₂ : StateM Watch α}
    (ha : c → WSim a₁ a₂) (hb : ¬c → WSim b₁ b₂) : WSim (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

open CPU

theorem getRegs : WSim (getRegs (σ := NES)) (getRegs (σ := Watch)) :=
  ⟨Sticky.getRegs, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem modRegs (f : Regs → Regs) : WSim (modRegs (σ := NES) f) (modRegs (σ := Watch) f) :=
  ⟨Sticky.modRegs f, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem rd (a : UInt16) : WSim (rd (σ := NES) a) (rd (σ := Watch) a) := by
  refine ⟨Sticky.rd a, fun ⟨n, f⟩ => ⟨rfl, rfl, fun h => ?_⟩⟩
  change (f || a == 0x4015 || (n.dmaPending && n.dmaPage == 0x40)) = true at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨hd, hp⟩
  · exact Or.inl h
  · subst h
    right
    show (rdS n 0x4015).2.unmodelled = true
    unfold rdS
    exact readCycle_4015 _
  · right
    show (rdS n a).2.unmodelled = true
    have : n = { n with dmaPending := true } := by cases n; simp_all
    rw [this]
    exact oamDma_page40 n a hp

theorem wr (a : UInt16) (b : UInt8) : WSim (wr (σ := NES) a b) (wr (σ := Watch) a b) := by
  refine ⟨Sticky.wr a b, fun ⟨n, f⟩ => ⟨rfl, rfl, fun h => ?_⟩⟩
  change (f || (a == 0x4015 && b &&& 0x10 != 0)) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨ha, hb⟩
  · exact Or.inl h
  · subst ha
    exact Or.inr (wrS_4015 n b (by simpa using hb))

theorem idle : WSim (idle (σ := NES)) (idle (σ := Watch)) :=
  ⟨Sticky.idle, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem unsupported : WSim (unsupported (σ := NES)) (unsupported (σ := Watch)) :=
  ⟨Sticky.unsupported, fun ⟨_, _⟩ => ⟨rfl, rfl, fun _ => Or.inr rfl⟩⟩

theorem nmiPending : WSim (nmiPending (σ := NES)) (nmiPending (σ := Watch)) :=
  ⟨Sticky.nmiPending, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem clearNmiPending : WSim (clearNmiPending (σ := NES)) (clearNmiPending (σ := Watch)) :=
  ⟨Sticky.clearNmiPending, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem nmiPolled : WSim (nmiPolled (σ := NES)) (nmiPolled (σ := Watch)) :=
  ⟨Sticky.nmiPolled, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

theorem setNmiPolled (b : Bool) : WSim (setNmiPolled (σ := NES) b) (setNmiPolled (σ := Watch) b) :=
  ⟨Sticky.setNmiPolled b, fun ⟨_, _⟩ => ⟨rfl, rfl, fun h => Or.inl h⟩⟩

syntax "wsim_tac" : tactic
macro_rules
  | `(tactic| wsim_tac) => `(tactic| (
      sim_unfold
      repeat' (first
        | with_reducible exact WSim.getRegs | with_reducible exact WSim.modRegs _
        | with_reducible exact WSim.rd _ | with_reducible exact WSim.wr _ _
        | with_reducible exact WSim.idle | with_reducible exact WSim.unsupported
        | with_reducible exact WSim.clearNmiPending | with_reducible exact WSim.pure _
        | with_reducible exact WSim.setNmiPolled _
        | with_reducible exact WSim.nmiPolled | with_reducible exact WSim.nmiPending
        | with_reducible refine WSim.bind ?_ (fun _ => ?_)
        | with_reducible refine WSim.ite (fun _ => ?_) (fun _ => ?_)
        | split
        | dsimp only
        | simp only [Bool.or_self, Bool.false_or, Bool.or_false])))

theorem fetch : WSim (CPU.fetch (σ := NES)) (CPU.fetch (σ := Watch)) := by wsim_tac


end WSim

end Smb.Boot.WatchSim

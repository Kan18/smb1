import Smb.Level.Leg
import Smb.Level.RegionStep
import Smb.Sim.RealHandlerTail
import Smb.Sim.EntryPrologue
import Smb.Sim.Table
import Smb.Sim.RunC

/-!
# Segments of one handler run, for any level

`Thru S V c Q`: from the CPU state `c`, with any device, a clean run stays sound until it reaches a
state in `Q`. The device may keep it from getting there (the sprite-0 wait), so nothing is claimed
about termination. Reaching `Q` is the only way on: `Thru.bind` continues from there, and a case
split on the state in between is an ordinary case split in Lean.

A segment says nothing about which routine it is, and it composes without a table of program
counters. Two kinds of proof produce one:

* `Thru.of_table`: a checked box table (`checkM`) over a region of the ROM;
* `Thru.value`, `Thru.segOk`, `Thru.runC`: a theorem proved elsewhere about the same routine, on the
  plain machine or on any device, adds its values at the end. The table only has to show that the
  run is sound, so it can stay small.

`handler` turns a segment from `$808F` (after the five instructions of the prologue) to `$8178` (the
five instructions of the return) into what a `Leg` asks for: `Safe`, and the state after each `Tick`.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach

variable {δ : Type} [Device δ]

/-- The first `k` instructions trip no guard, do not show the event, and are regular with NMIs off,
all before the tail at `$8178` and before any program counter of `V`. -/
structure Sound (S : Spec) (V : List UInt16) (t : Plan.Mach δ) (k : Nat) : Prop where
  bad : ∀ j, j ≤ k → (Plan.Mach.run j t).p.bad = false
  quiet : ∀ j, j ≤ k → S.out (Plan.Mach.run j t).p.ram = false
  good : ∀ j, j < k → Good t j
  before : ∀ j, j < k → pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC ∧ pcAt t j ∉ V

/-- **A segment.** A clean run from `c` is sound until it reaches `Q`. `V` lists program counters
it does not visit before that, so that reaching one of them is a first visit. -/
def Thru (S : Spec) (V : List UInt16) (c : Plan.Core) (Q : Plan.Core → Prop) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, S.Clean t k →
    (Sound S V t k ∧ pcAt t k ≠ 0x8178 ∧ pcAt t k ≠ Plan.idlePC) ∨
      ∃ m, m ≤ k ∧ Sound S V t m ∧ Q (Plan.Mach.run m t).core

theorem Sound.add {S : Spec} {V : List UInt16} {t : Plan.Mach δ} {m k : Nat} (h : Sound S V t m)
    (h' : Sound S V (Plan.Mach.run m t) k) : Sound S V t (m + k) := by
  have cut {j : Nat} {p : Nat → Prop} (lo : j ≤ m → p j) (hi : ∀ d, j = m + d → p (m + d)) : p j := by
    rcases Nat.lt_or_ge m j with h | h
    · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
      rw [e]; exact hi d e
    · exact lo h
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · refine cut (p := fun j => (Plan.Mach.run j t).p.bad = false) (h.bad j) fun d e => ?_
    rw [mach_run_add]; exact h'.bad d (by omega)
  · refine cut (p := fun j => S.out (Plan.Mach.run j t).p.ram = false) (h.quiet j) fun d e => ?_
    rw [mach_run_add]; exact h'.quiet d (by omega)
  · rcases Nat.lt_or_ge j m with hlt | hge
    · exact h.good j hlt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      exact (good_add t m d).2 (h'.good d (by omega))
  · rcases Nat.lt_or_ge j m with hlt | hge
    · exact h.before j hlt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [pcAt_add]; exact h'.before d (by omega)

theorem clean_le {S : Spec} {t : Plan.Mach δ} {j k : Nat} (h : S.Clean t k) (hj : j ≤ k) : S.Clean t j :=
  fun i hi => h i (Nat.le_trans hi hj)

theorem clean_add {S : Spec} {t : Plan.Mach δ} {m k : Nat} (h : S.Clean t (m + k)) :
    S.Clean (Plan.Mach.run m t) k := fun i hi => by
  rw [← mach_run_add]; exact h _ (by omega)

namespace Thru
variable {S : Spec} {V : List UInt16} {c : Plan.Core} {Q R : Plan.Core → Prop}

/-- Nothing left to run. -/
theorem done (hb : c.p.bad = false) (ho : S.out c.p.ram = false) (h : Q c) : Thru S V c Q := by
  intro δ _ t e k _
  subst e
  refine Or.inr ⟨0, Nat.zero_le _, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, h⟩
  · rw [Nat.le_zero.1 hj]; exact hb
  · rw [Nat.le_zero.1 hj]; exact ho
  · omega
  · omega

/-- **Composition.** -/
theorem bind (h : Thru S V c Q) (g : ∀ c', Q c' → Thru S V c' R) : Thru S V c R := by
  intro δ _ t e k hk
  rcases h δ t e k hk with h | ⟨m, hm, sm, q⟩
  · exact Or.inl h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases g _ q δ (Plan.Mach.run m t) rfl d (clean_add hk) with ⟨s, a, b⟩ | ⟨n, hn, s, r⟩
  · exact Or.inl ⟨sm.add s, by rw [pcAt_add]; exact a, by rw [pcAt_add]; exact b⟩
  · exact Or.inr ⟨m + n, by omega, sm.add s, by rw [mach_run_add]; exact r⟩

theorem mono (h : Thru S V c Q) (g : ∀ c', Q c' → R c') : Thru S V c R := by
  intro δ _ t e k hk
  exact (h δ t e k hk).imp_right fun ⟨m, hm, s, q⟩ => ⟨m, hm, s, g _ q⟩

theorem mono_avoid {W : List UInt16} (h : Thru S V c Q) (hw : ∀ a, a ∈ W → a ∈ V) : Thru S W c Q := by
  have lift {δ : Type} [Device δ] {t : Plan.Mach δ} {k : Nat} (s : Sound S V t k) : Sound S W t k :=
    ⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, fun h => (s.before j hj).2.2 (hw _ h)⟩⟩
  intro δ _ t e k hk
  exact (h δ t e k hk).imp (fun ⟨s, a⟩ => ⟨lift s, a⟩) fun ⟨m, hm, s, q⟩ => ⟨m, hm, lift s, q⟩

/-- **Values from elsewhere.** A fact `Z` that holds at the first visit to `b`, however it was proved,
holds where the segment ends if it ends at `b`. -/
theorem at_first (h : Thru S V c Q) {b : UInt16} (hb : b ∈ V) (hq : ∀ c', Q c' → c'.p.regs.pc = b) {Z : Plan.Core → Prop}
    (hz : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, S.Clean t k → (Plan.Mach.run k t).p.bad = false →
      (∀ j, j < k → pcAt t j ≠ b) → pcAt t k = b → Z (Plan.Mach.run k t).core) : Thru S V c fun c' => Q c' ∧ Z c' := by
  intro δ _ t e k hk
  refine (h δ t e k hk).imp_right fun ⟨m, hm, s, q⟩ => ⟨m, hm, s, q, ?_⟩
  exact hz δ t e m (fun i hi => hk i (Nat.le_trans hi hm)) (s.bad m (Nat.le_refl _))
    (fun j hj e => (s.before j hj).2.2 (e ▸ hb)) (hq _ q)

/-- Values from a theorem about the plain machine: the routine run from `c` first reaches `b` in `s'`. -/
theorem value (h : Thru S V c Q) {b : UInt16} (hb : b ∈ V) (hq : ∀ c', Q c' → c'.p.regs.pc = b) {F : Nat} {Z : Plain → Prop}
    (hr : ∃ s', ((CPU.runTo (σ := Plain) b F).run c.p).2 = s' ∧ s'.regs.pc = b ∧ s'.bad = false ∧ Z s') :
    Thru S V c fun c' => Q c' ∧ Z c'.p := by
  obtain ⟨s', hr, hpc, hbad, hz⟩ := hr
  refine h.at_first hb hq fun δ _ t e k _ _ first hit => ?_
  subst e
  rw [show (Plan.Mach.run k t).core.p = s' from post_of_call t hr hpc hbad first hit]
  exact hz

/-- Values from a `SegOk`. -/
theorem segOk (h : Thru S V c Q) {P : Plan.Core → Prop} {D : UInt16 → Bool} {b : UInt16} {Z : Plan.Core → Plan.Core → Prop}
    (hs : SegOk P D b Z) (hp : P c) (hb : b ∈ V) (hq : ∀ c', Q c' → c'.p.regs.pc = b) :
    Thru S V c fun c' => Q c' ∧ Z c c' :=
  h.at_first hb hq fun δ _ t e k _ _ first hit => by subst e; exact (hs δ t hp k first).2.2 hit

/-- Values from a piece for runs within 1-1's buffer limits. -/
theorem runC (h : Thru S V c Q) {P Z : Plan.Core → Prop} {W : List UInt16} {b : UInt16} (hs : RunC P W b Z) (hp : P c)
    (hb : b ∈ V) (hq : ∀ c', Q c' → c'.p.regs.pc = b) (ok : ∀ r, S.ok r = true → cleanRam r = true) :
    Thru S V c fun c' => Q c' ∧ Z c' :=
  h.at_first hb hq fun δ _ t e k cl _ first hit => by
    subst e; exact (hs δ t hp k first fun j hj => ok _ (cl j hj)).2.2.2 hit

/-- A staged theorem about the same routine gives the state at its end. -/
theorem first {P Z : Plan.Core → Prop} {W : List UInt16} {b : UInt16} (h : Thru S (b :: V) c Q)
    (hq : ∀ c', Q c' → c'.p.regs.pc = b) (hs : Run P W b Z) (hp : P c) : Thru S V c Z :=
  ((h.segOk hs hp List.mem_cons_self hq).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun _ x => x.2

/-- The same for a theorem about runs within 1-1's buffer limits. -/
theorem firstC {P Z : Plan.Core → Prop} {W : List UInt16} {b : UInt16} (h : Thru S (b :: V) c Q)
    (hq : ∀ c', Q c' → c'.p.regs.pc = b) (hs : RunC P W b Z) (hp : P c) (ok : ∀ r, S.ok r = true → cleanRam r = true) :
    Thru S V c Z :=
  ((h.runC hs hp List.mem_cons_self hq ok).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun _ x => x.2

/-- The states a segment ends in are sound and met on a clean run. -/
theorem facts (h : Thru S V c Q) :
    Thru S V c fun c' => Q c' ∧ c'.p.bad = false ∧ S.out c'.p.ram = false ∧ S.ok c'.p.ram = true := by
  intro δ _ t e k hk
  exact (h δ t e k hk).imp_right fun ⟨m, hm, s, q⟩ =>
    ⟨m, hm, s, q, s.bad m (Nat.le_refl _), s.quiet m (Nat.le_refl _), hk m hm⟩

end Thru

/-! ## Segments from box tables -/

/-- What a region's box must satisfy, unless the region ends there: in ROM, no read-modify-write of
PPU register 0, and not at the area clear, the tail, the idle loop or in `V`. -/
def stepBoxOk (V : List UInt16) (b : Box) : Bool :=
  Slice.rmwOkBox b && b.pc != 0x90CC && b.pc != 0x8178 && b.pc != Plan.idlePC && !V.contains b.pc

/-- The region's table is closed except at `exit`, and its boxes are regular. -/
def regionOk (V : List UInt16) (exit prot : UInt16 → Bool) (g : Global) (T : Table) : Bool :=
  checkM Slice.rom exit prot g T && Slice.allBoxes T fun b => exit b.pc || stepBoxOk V b

/-- How a region run from `c` ends at `c'`: at an exit, in a state some box allows. -/
structure Exit (exit prot : UInt16 → Bool) (g : Global) (T : Table) (c c' : Plan.Core) : Prop where
  pc : exit c'.p.regs.pc = true
  code : Code Slice.rom c'.p
  off : c'.ctrl &&& 0x80 = 0
  box : ∃ b ∈ T.at c'.p.regs.pc, Holds prot g c.p.ram b c'.p

/-- A box without the region's global bounds. -/
theorem toG0 {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {b : Box} {s : Plain}
    (h : Holds prot g ram0 b s) : Holds prot Slice.G0 ram0 b s := { h with glob := fun _ => rfl }

/-- **A segment from a checked region.** `lim`: a clean state with the protected cells of the start
keeps the limits the table assumes. `quiet`: the protected cells decide the event. -/
theorem Thru.of_table {S : Spec} {V : List UInt16} {exit prot : UInt16 → Bool} {g : Global} {T : Table} {c : Plan.Core} {e : Box}
    (hok : regionOk V exit prot g T = true) (hent : entryIn g T e = true)
    (code : Code Slice.rom c.p) (off : c.ctrl &&& 0x80 = 0) (hold : Holds prot g c.p.ram e c.p)
    (lim : ∀ r : Ram, (∀ i, prot i = true → r i = c.p.ram i) → S.ok r = true → AssumedOk g r)
    (quiet : ∀ r : Ram, (∀ i, prot i = true → r i = c.p.ram i) → S.out r = false) :
    Thru S V c (Exit exit prot g T c) := by
  intro δ _ t e k hk
  subst e
  simp only [regionOk, Bool.and_eq_true] at hok
  obtain ⟨hchk, hall⟩ := hok
  have h0 : MInv Slice.rom prot g t.p.ram T t := ⟨code, inv_of_entry hent hold⟩
  -- the invariant, its frame and the assumed limits go together
  have inv : ∀ j, j ≤ k → (∀ i, i < j → exit (Plan.Mach.run i t).p.regs.pc = false) →
      (∀ i, i ≤ j → MInv Slice.rom prot g t.p.ram T (Plan.Mach.run i t)) ∧
      ∀ i, i < j → ((Plan.Mach.run (i + 1) t).ctrl = (Plan.Mach.run i t).ctrl ∨
        (Plan.Mach.run (i + 1) t).ctrl &&& 0x80 = 0) := by
    intro j
    induction j with
    | zero => exact fun _ _ => ⟨fun i hi => by rw [Nat.le_zero.1 hi]; exact h0, fun i hi => by omega⟩
    | succ j ih =>
      intro hj hx
      obtain ⟨hi, hc⟩ := ih (by omega) (fun i hi => hx i (by omega))
      have hs := minv_step_frame hchk (hi j (Nat.le_refl _)) (hx j (Nat.lt_succ_self _))
        fun frame => lim _ frame (by rw [← Slice.run_succ]; exact hk _ hj)
      refine ⟨fun i hle => ?_, fun i hlt => ?_⟩
      · rcases Nat.le_succ_iff.1 hle with h | rfl
        · exact hi i h
        · rw [Slice.run_succ]; exact hs.1
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | rfl
        · exact hc i h
        · rw [Slice.run_succ]; exact hs.2
  have sound : ∀ m, m ≤ k → (∀ i, i < m → exit (Plan.Mach.run i t).p.regs.pc = false) → Sound S V t m := by
    intro m hm hx
    obtain ⟨hi, hc⟩ := inv m hm hx
    have hnmi := nmi_off_run off hc
    have box : ∀ j, j < m → Good t j ∧ pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC ∧ pcAt t j ∉ V := by
      intro j hj
      obtain ⟨hcode, b, hb, hh⟩ := hi j (Nat.le_of_lt hj)
      have hb' := Slice.allBoxes_at hall hb
      have pcb : pcAt t j = b.pc := hh.pc
      have nx : exit b.pc = false := by rw [← hh.pc]; exact hx j hj
      simp only [nx, Bool.false_or, stepBoxOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hb'
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb'
      rw [pcb]
      exact ⟨⟨Slice.pc_of_box (toG0 hh) h1, by rw [pcb]; exact h2, Slice.not_rmw_of_box hcode (toG0 hh) h1, hnmi (j + 1) hj⟩, h3, h4, h5⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => (box j hj).1, fun j hj => (box j hj).2⟩
    · obtain ⟨_, b, _, hh⟩ := hi j hj
      exact hh.bad
    · obtain ⟨_, b, _, hh⟩ := hi j hj
      exact quiet _ hh.frame
  classical
  by_cases hit : ∃ m, m ≤ k ∧ exit (Plan.Mach.run m t).p.regs.pc = true
  · obtain ⟨m, hm, pc, first⟩ := Slice.first_hit k hit
    have first : ∀ i, i < m → exit (Plan.Mach.run i t).p.regs.pc = false := fun i hi => by simpa using first i hi
    have hs := sound m hm first
    obtain ⟨hi, hc⟩ := inv m hm first
    have last := nmi_off_run off hc m (Nat.le_refl _)
    simp only [nmiOn, bne_eq_false_iff_eq] at last
    obtain ⟨hcode, b, hb, hh⟩ := hi m (Nat.le_refl _)
    refine Or.inr ⟨m, hm, hs, pc, hcode, last, ⟨b, hb, hh⟩⟩
  · have none : ∀ i, i ≤ k → exit (Plan.Mach.run i t).p.regs.pc = false := fun i hi => by
      cases h : exit (Plan.Mach.run i t).p.regs.pc
      · rfl
      · exact absurd ⟨i, hi, h⟩ hit
    refine Or.inl ⟨sound k (Nat.le_refl _) fun i hi => none i (Nat.le_of_lt hi), ?_⟩
    obtain ⟨_, b, hb, hh⟩ := (inv k (Nat.le_refl _) fun i hi => none i (Nat.le_of_lt hi)).1 k (Nat.le_refl _)
    have hb' := Slice.allBoxes_at hall hb
    have nx : exit b.pc = false := by rw [← hh.pc]; exact none k (Nat.le_refl _)
    simp only [nx, Bool.false_or, stepBoxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb'
    show (Plan.Mach.run k t).p.regs.pc ≠ _ ∧ (Plan.Mach.run k t).p.regs.pc ≠ _
    rw [hh.pc]; exact ⟨hb'.1.1.2, hb'.1.2⟩

#print axioms Thru.of_table

/-! ## A whole handler run -/

/-- The bytes of the interrupted frame that the return needs, and the mask `$2000` is restored from. -/
structure Frame (r : Ram) : Prop where
  saved : ChainCase.SavedFrame r
  ctrl : r 0x778 < 0x80

/-- The entry states of the handler with RAM in `I`. Every class of a leg is a clocked union of these. -/
structure Entry (I : Ram → Prop) (c : Plan.Core) : Prop where
  pc : c.p.regs.pc = 0x8082
  sp : c.p.regs.s = 0xFC
  bad : c.p.bad = false
  i : c.p.regs.p &&& 4 ≠ 0
  code : Code romB c.p
  frame : Frame c.p.ram
  /-- The interrupt leaves these four flags as it saves them. -/
  flags : c.p.regs.p &&& 0x3C = c.p.ram 0x1FD &&& 0x3C
  ram : I c.p.ram

/-- At `pc`, `S = s`, NMIs off, RAM in `I`. -/
structure Mid (pc : UInt16) (s : UInt8) (I : Ram → Prop) (c : Plan.Core) : Prop where
  here : At pc s c
  ram : I c.p.ram

/-- The state in which the body of the handler starts. -/
abbrev Head (I : Ram → Prop) : Plan.Core → Prop := Mid 0x808F 0xFC I

/-- The state in which the tail of the handler starts. -/
abbrev Tail (J : Ram → Prop) : Plan.Core → Prop := Mid 0x8178 0xFB fun r => J r ∧ Frame r

private theorem pro_before : ∀ j, j < 5 → proPC j ≠ 0x8178 ∧ proPC j ≠ Plan.idlePC := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

section Handler
variable {S : Spec} {J : Ram → Prop} {r₀ : Ram} {c₀ : Plan.Core}

/-- The body of a run that starts in `c₀`: after the five instructions of the prologue, to the tail. -/
def Body (S : Spec) (r₀ : Ram) (J : Ram → Prop) (c₀ : Plan.Core) : Prop :=
  ∀ {δ : Type} [Device δ] (t : Plan.Mach δ), t.core = c₀ → Head (· = r₀) (Plan.Mach.run 5 t).core →
    ∀ k, S.Clean (Plan.Mach.run 5 t) k → (Sound S [] (Plan.Mach.run 5 t) k ∧ pcAt (Plan.Mach.run 5 t) k ≠ 0x8178 ∧
      pcAt (Plan.Mach.run 5 t) k ≠ Plan.idlePC) ∨
        ∃ m, m ≤ k ∧ Sound S [] (Plan.Mach.run 5 t) m ∧ Tail J (Plan.Mach.run m (Plan.Mach.run 5 t)).core

/-- A clean prefix that has not gone past the tail's first instruction. -/
private structure Upto (S : Spec) (J : Ram → Prop) (t : Plan.Mach δ) (k : Nat) : Prop where
  bad : (Plan.Mach.run k t).p.bad = false
  quiet : S.out (Plan.Mach.run k t).p.ram = false
  instr : ∀ j, j < k → RealHandler.Instruction t j ∧ (5 ≤ j → nmiOn t (j + 1) = false)
  tail : pcAt t k = 0x8178 → Tail J (Plan.Mach.run k t).core
  idle : pcAt t k ≠ Plan.idlePC

private theorem upto (quiet : S.out r₀ = false)
    (body : Body S r₀ J c₀) (t : Plan.Mach δ) (ht : t.core = c₀) (he : Entry (· = r₀) t.core) (k : Nat) (hcl : S.Clean t k)
    (first : ∀ j, j < k → pcAt t j ≠ 0x8178) : Upto S J t k := by
  have hr : t.p.ram = r₀ := he.ram
  have pre := EntryPrologue.«prefix» (I := (· = r₀)) (r := r₀) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (hr ▸ fun _ _ => rfl) hr
  have steps : ∀ j, j < 5 → RealHandler.Instruction t j := fun j hj =>
    ⟨(pre.instr j hj).1, (pre.instr j hj).2.1, (pre.instr j hj).2.2.1⟩
  rcases Nat.lt_or_ge k 5 with h | h
  · have pc : pcAt t k = proPC k := pre.pc k h
    exact ⟨pre.bad k (by omega), by rw [pre.ram k (by omega), hr]; exact quiet,
      fun j hj => ⟨steps j (by omega), fun _ => by omega⟩,
      fun e => absurd (pc.symm.trans e) (pro_before k h).1, by rw [pc]; exact (pro_before k h).2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : Sound S [] (Plan.Mach.run 5 t) d ∧ ((pcAt (Plan.Mach.run 5 t) d ≠ 0x8178 ∧ pcAt (Plan.Mach.run 5 t) d ≠ Plan.idlePC) ∨
      Tail J (Plan.Mach.run d (Plan.Mach.run 5 t)).core) := by
    rcases body t ht ⟨pre.stage.here, pre.stage.inv⟩ d (clean_add hcl) with ⟨s, a, b⟩ | ⟨m, hm, s, q⟩
    · exact ⟨s, Or.inl ⟨a, b⟩⟩
    · have : m = d := by
        rcases Nat.eq_or_lt_of_le hm with e | hlt
        · exact e
        · exact absurd (by rw [pcAt_add]; exact q.here.pc) (first (5 + m) (by omega))
      subst this
      exact ⟨s, Or.inr q⟩
  obtain ⟨s, q⟩ := key
  refine ⟨by rw [mach_run_add]; exact s.bad d (Nat.le_refl _), by rw [mach_run_add]; exact s.quiet d (Nat.le_refl _),
    fun j hj => ?_, fun e => ?_, ?_⟩
  · rcases Nat.lt_or_ge j 5 with hl | hr
    · exact ⟨steps j hl, fun _ => by omega⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
      have g := (good_add t 5 i).2 (s.good i (by omega))
      exact ⟨⟨g.1, g.2.1, g.2.2.1⟩, fun _ => g.2.2.2⟩
  · rw [pcAt_add] at e
    rw [mach_run_add]
    exact q.resolve_left fun h => h.1 e
  · rw [pcAt_add]
    rcases q with h | h
    · exact h.2
    · rw [show pcAt (Plan.Mach.run 5 t) d = 0x8178 from h.here.pc]; decide

private theorem ret_flags (v : UInt8) (h : v &&& 0x34 = 0x24) : ((v &&& 0xEF ||| 0x20) ||| 4) &&& 0x3C = v &&& 0x3C := by
  bv_decide

/-- From the first visit to the tail: the run returns five instructions later into the next entry. -/
private theorem returns (t : Plan.Mach δ) (m : Nat) (h : Tail J (Plan.Mach.run m t).core) :
    pcAt t (m + 5) = Plan.idlePC ∧ (∀ j, j < 5 → pcAt t (m + j) ≠ Plan.idlePC) ∧
      (∀ j, j ≤ 5 → (Plan.Mach.run (m + j) t).p.bad = false ∧ (Plan.Mach.run (m + j) t).p.ram = (Plan.Mach.run m t).p.ram) ∧
      (∀ j, j < 5 → RealHandler.Instruction t (m + j) ∧ (Enables (Plan.Mach.run m t) j → j = 3)) ∧
      Entry J (enterCore (Plan.Mach.run (m + 5) t).core) := by
  obtain ⟨here, hj, hf⟩ := h
  obtain ⟨done, ff, pc, s, bad, code, ram, inv, _, fr⟩ := ChainCase.tail_next (Plan.Mach.run m t)
    (Inv := fun r => r = (Plan.Mach.run m t).p.ram) (r := (Plan.Mach.run m t).p.ram)
    ⟨here, fun _ _ => rfl, rfl, by intro e he; simp [frameS] at he⟩ hf.saved
  have mask : ∀ v : UInt8, v &&& 0x34 = 0x24 → v &&& 4 ≠ 0 := by intro v hv; bv_decide
  have tp : Slice.TailPre (Plan.Mach.run m t) :=
    ⟨here.pc, here.sp, here.bad, here.i, Slice.tailCode here.code, mask _ hf.saved.1, hf.saved.2.1, hf.saved.2.2⟩
  have ins := RealHandler.tail_instructions _ tp here.code
  have keep := (Slice.tail_run _ tp).1
  have flag : (enterCore (Plan.Mach.run 5 (Plan.Mach.run m t)).core).p.regs.p &&& 4 ≠ 0 := by
    have hc : Code romB (Plan.Mach.run 5 (Plan.Mach.run m t)).p := fun a ha => by
      rw [(keep 5 (by omega)).2.2]; exact here.code a ha
    rw [(Slice.exit_of_tail (Plan.Mach.run 5 (Plan.Mach.run m t)).core hc done.2 ff (keep 5 (by omega)).1).2.2.2.2.1]
    generalize (Plan.Mach.run 5 (Plan.Mach.run m t)).core.p.regs.p = v
    bv_decide
  have fl : (enterCore (Plan.Mach.run 5 (Plan.Mach.run m t)).core).p.regs.p &&& 0x3C =
      (enterCore (Plan.Mach.run 5 (Plan.Mach.run m t)).core).p.ram 0x1FD &&& 0x3C := by
    have hc : Code romB (Plan.Mach.run 5 (Plan.Mach.run m t)).p := fun a ha => by
      rw [(keep 5 (by omega)).2.2]; exact here.code a ha
    rw [(Slice.exit_of_tail (Plan.Mach.run 5 (Plan.Mach.run m t)).core hc done.2 ff (keep 5 (by omega)).1).2.2.2.2.1, ram,
      show (Plan.Mach.run 5 (Plan.Mach.run m t)).core.p.regs.p = _ from (Slice.tail_run _ tp).2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact ret_flags _ hf.saved.1
  refine ⟨by rw [pcAt_add]; exact done.2, fun j hj => by rw [pcAt_add]; exact done.1 j hj,
    fun j hj => by rw [mach_run_add]; exact ⟨(keep j hj).1, (keep j hj).2.1⟩,
    fun j hj => ⟨(RealHandler.Instruction.shift t m j).1 (ins.1 j hj).1, (ins.1 j hj).2⟩, ?_⟩
  rw [mach_run_add]
  exact ⟨pc, s, bad, flag, code, ⟨fr, by rw [ram]; exact hf.ctrl⟩, fl, by rw [ram]; exact hj⟩

/-- **A handler run from its body.** If the segment from `$808F` to `$8178` is proved for the RAM
`r₀`, the handler run from an entry with that RAM is safe, costs one frame, and returns into an entry with
RAM in `J`. -/
theorem handler_of {c : Plan.Core} (quiet : S.out r₀ = false) (body : Body S r₀ J c) (he : Entry (· = r₀) c) :
    Safe S c ∧ ∀ n c', Tick S c n c' → n = 1 ∧ Entry J c' := by
  classical
  constructor
  · intro δ _ t e k inside hcl
    subst e
    by_cases hit : ∃ m, m ≤ k ∧ pcAt t m = 0x8178
    · obtain ⟨m, hm, pc, first⟩ := Slice.first_hit k hit
      have u := upto quiet body t rfl he m (clean_le hcl hm) first
      obtain ⟨ret, _, keep, ins, _⟩ := returns t m (u.tail pc)
      have bound : k ≤ m + 5 := Nat.le_of_not_lt fun h => inside _ h ret
      have all : ∀ j, j < k → RealHandler.Instruction t j := fun j hj => by
        rcases Nat.lt_or_ge j m with h | h
        · exact (u.instr j h).1
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          exact (ins d (by omega)).1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      refine ⟨(keep d (by omega)).1, ⟨⟨fun j h5 hj he => ?_, fun i _ hij hj h _ => ((all i (by omega)).noClear h.1).elim,
        fun j hj => (all j hj).noRmw⟩, fun j hj => (all j hj).rom⟩, by rw [(keep d (by omega)).2]; exact u.quiet⟩
      rcases Nat.lt_or_ge j m with h | h
      · exact Bool.noConfusion (((u.instr j h).2 h5).symm.trans he.2)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        have loc : Enables (Plan.Mach.run m t) i := by
          simpa only [Enables, nmiOn, Nat.add_assoc, ← mach_run_add] using he
        obtain rfl := (ins i (by omega)).2 loc
        exact ⟨by omega, by simpa using pc, fun _ => ret⟩
    · have first : ∀ j, j < k → pcAt t j ≠ 0x8178 := fun j hj e => hit ⟨j, by omega, e⟩
      have u := upto quiet body t rfl he k hcl first
      exact ⟨u.bad, ⟨⟨fun j h5 hj he => Bool.noConfusion (((u.instr j hj).2 h5).symm.trans he.2),
        fun i _ hij hj h _ => ((u.instr i (by omega)).1.noClear h.1).elim,
        fun j hj => (u.instr j hj).1.noRmw⟩, fun j hj => (u.instr j hj).1.rom⟩, u.quiet⟩
  · rintro n c' ⟨δ, _, t, k, e, done, hcl, rfl, cost⟩
    subst e
    have hit : ∃ m, m ≤ k ∧ pcAt t m = 0x8178 := by
      apply Classical.byContradiction
      intro none
      exact (upto quiet body t rfl he k hcl fun j hj e => none ⟨j, by omega, e⟩).idle done.2
    obtain ⟨m, hm, pc, first⟩ := Slice.first_hit k hit
    have u := upto quiet body t rfl he m (clean_le hcl hm) first
    obtain ⟨ret, stay, _, ins, next⟩ := returns t m (u.tail pc)
    have len : k = m + 5 := by
      rcases Nat.lt_trichotomy k (m + 5) with h | h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact absurd done.2 (stay d (by omega))
      · exact h
      · exact absurd ret (done.1 _ h)
    subst len
    refine ⟨?_, next⟩
    rcases cost with h | ⟨_, j, hj, h, _⟩
    · exact h.1
    · rcases Nat.lt_or_ge j m with hlt | hge
      · exact absurd h (u.instr j hlt).1.noClear
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rcases Nat.eq_or_lt_of_le hj with e | hlt
        · rw [e] at h; exact absurd (ret.symm.trans h) (by decide)
        · exact absurd h (ins d (by omega)).1.noClear

/-- The same, when the body needs no more than the RAM it starts with. -/
theorem handler (quiet : S.out r₀ = false) (body : ∀ c, Head (· = r₀) c → Thru S [] c (Tail J))
    {c : Plan.Core} (he : Entry (· = r₀) c) :
    Safe S c ∧ ∀ n c', Tick S c n c' → n = 1 ∧ Entry J c' := handler_of quiet (fun {δ} _ _ _ h => body _ h δ _ rfl) he
end Handler

#print axioms handler
end Smb.Level

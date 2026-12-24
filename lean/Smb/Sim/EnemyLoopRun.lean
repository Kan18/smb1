import Smb.Sim.Leaf.EnemyLoop
import Smb.Sim.RunPlay
import Smb.Sim.RunDone
import Smb.Exec.Play.Step

/-!
# The empty enemy loop as the proved row of `enemies` (`$AF01` → `$AF10`, S = `$F9`)

`enemy_loop` (`Leaf/EnemyLoop.lean`) is a two-exit segment: from `$AF01` with
`spec_enemyLoop.P` (all six slots empty, `$110`–`$115` = 0, the E1 cells, a `STREAM3` case) to the first of `$AF10`
and `$C1D5`. Its `LoopOut` keeps at `$AF10` only `AgreeM` and S; the `Stage` at `$AF10` also needs `At` (`I`, `bad`,
code, NMI off), the caller frame `$1FA`/`$1FB` and the invariant. These come from the raw post `LoopRaw` (the
two tables' invariants), which `enemy_loop` gives with `LoopOut`.

* **The split is on the machine RAM, not the model.** `P` reads cells outside `Mcell` (`$0F`–`$14`, `$110`–`$115`,
  `$E7`–`$EA`, `$739`–`$73B`, …). The proved row has `P c.p.ram` in its precondition; the open row has `¬ P c.p.ram`.
  Nothing about `P` is asked of `Inv`.
* **`$C1D5`** (a load, or a row-`$E` record in the extended range): the open piece `load` from `LoadPre` (exactly the
  states proved reachable there) to `$AF10`, linked by `segE_then`.
* **Outcomes**: `r` and `withPair r (pairOf r)` with `e` unchanged (which one the ROM takes is decided by the entry
  state; the statement leaves it free), then the load's.
* **The invariant**: `LoopKeeps Inv`, an open field. The loop writes cells outside both tables' `prot`.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Model.Play

/-- The empty loop's domain: the two tables. -/
def DomL (a : UInt16) : Bool := !(spec_enemyLoop.T.at a).isEmpty || !(spec_enemyLoopB.T.at a).isEmpty

/-- The cells both tables keep (`prot` of each): every model cell but `$750`/`$751`, and `$1FA`–`$1FF`. -/
def keptL (a : UInt16) : Bool := spec_enemyLoop.cfg.protFn a && spec_enemyLoopB.cfg.protFn a

theorem keptL_frame : keptL 0x1FA = true ∧ keptL 0x1FB = true := by native_decide

theorem raw_keep {c c' : Plan.Core} (h : LoopRaw c c') (hpc : c'.p.regs.pc = 0xAF10) :
    ∀ a, keptL a = true → c'.p.ram a = c.p.ram a := by
  intro a ha
  simp only [keptL, Bool.and_eq_true] at ha
  rcases h with h1 | ⟨y, h1, _, h2⟩
  · exact (loop_post h1 hpc).2.2 a ha.1
  · obtain ⟨-, -, b, -, hh⟩ := h1
    exact ((loopB_post h2 hpc).2.2 a ha.2).trans (hh.frame a ha.1)

theorem raw_at {c c' : Plan.Core} (h : LoopRaw c c') (hpc : c'.p.regs.pc = 0xAF10) : At 0xAF10 0xF9 c' := by
  have hs : c'.p.regs.s = 0xF9 := by
    rcases h with h1 | ⟨y, -, -, h2⟩
    · exact (loop_post h1 hpc).1
    · exact (loopB_post h2 hpc).1
  have ht : ∃ T prot, TabAt T prot c' c' ∨ ∃ c₀, TabAt T prot c₀ c' := by
    rcases h with h1 | ⟨y, -, -, h2⟩
    · exact ⟨_, _, Or.inr ⟨_, h1⟩⟩
    · exact ⟨_, _, Or.inr ⟨_, h2⟩⟩
  obtain ⟨T, prot, ht⟩ := ht
  rcases ht with ⟨hc, hn, b, -, hh⟩ | ⟨c₀, hc, hn, b, -, hh⟩
  · exact ⟨hpc, hc, hh.bad, hh.i, hn, hs⟩
  · exact ⟨hpc, hc, hh.bad, hh.i, hn, hs⟩

/-- The `SmbExec` copies of `withPair`/`pairOf` (in `loopOuts`) are the same functions. -/
theorem _root_.Smb.Exec.Play.withPair_eq : @Smb.Exec.Play.withPair = @Smb.Sim.Leaf.withPair := rfl
theorem _root_.Smb.Exec.Play.pairOf_eq : @Smb.Exec.Play.pairOf = @Smb.Sim.Leaf.pairOf := rfl

theorem agreeM_withPair {x r : Ram} (h : AgreeM x r) :
    AgreeM (withPair x (pairOf x)) (withPair r (pairOf r)) := by
  have e : x 0x74E = r 0x74E := h 0x74E (by decide)
  intro i hi
  simp only [withPair, pairOf, e]
  split
  · rfl
  · split
    · rfl
    · exact h i hi

/-- **What `Inv` must survive** (open): a pass of the empty loop to `$AF10` from `P`. It keeps every cell both
tables protect, and one table's post alternative holds. -/
def LoopKeeps (Inv : Ram → Prop) : Prop :=
  ∀ x y, Inv x → spec_enemyLoop.P x → (∀ a, keptL a = true → y a = x a) →
    (spec_enemyLoop.Q x y ∨ spec_enemyLoopB.Q x y) → Inv y

/-- The states at `$C1D5` the loop reaches from `Stage Inv r` with `P` (what is proved there). -/
def LoadPre (Inv : Ram → Prop) (r : Ram) (c : Plan.Core) : Prop :=
  ∃ c₀, Stage Inv r 0xAF01 0xF9 c₀ ∧ spec_enemyLoop.P c₀.p.ram ∧ LoopRaw c₀ c ∧ c.p.regs.pc = 0xC1D5

theorem dom_EL : (List.range 65536).all (fun n => !DomL n.toUInt16 || dV [0xAF01, 0xAF10] n.toUInt16) = true := by
  native_decide

theorem R_enemyLoop (r : Regs) : spec_enemyLoop.R r := by
  simp [Spec.R, spec_enemyLoop, VS.mem]

/-- **The proved row of `enemies`**: from `Stage (Inv e) r` with `P` on the machine RAM, to `$AF10` in one of
`loopOuts e r`, or through `$C1D5` and the open `load` piece in one of its outcomes. -/
theorem enemies_proved {E : Type} {Inv : E → Ram → Prop} {e : E} {r : Ram} {L : List (Ram × E)}
    (hK : LoopKeeps (Inv e))
    (hL : Run (LoadPre (Inv e) r) [0xAF01, 0xAF10] 0xAF10 (fun c => ∃ o ∈ L, Stage (Inv o.2) o.1 0xAF10 0xF9 c)) :
    Run (fun c => Stage (Inv e) r 0xAF01 0xF9 c ∧ spec_enemyLoop.P c.p.ram) [0xAF01, 0xAF10] 0xAF10
      (fun c => ∃ o ∈ loopOuts e r ++ L, Stage (Inv o.2) o.1 0xAF10 0xF9 c) := by
  classical
  have hD := dom_of_all dom_EL
  intro δ _ t ⟨hs, hP⟩ k hk
  have hpre : At 0xAF01 0xF9 t.core ∧ spec_enemyLoop.R t.core.p.regs ∧ spec_enemyLoop.P t.core.p.ram :=
    ⟨hs.here, R_enemyLoop _, hP⟩
  by_cases hhit : ∃ j, j ≤ k ∧ pcAt t j = 0xC1D5
  · obtain ⟨j₁, hj₁k, hj₁, hmin⟩ := Smb.Slice.first_hit k hhit
    have hE : ∀ j, j < j₁ → ExitsL (pcAt t j) = false := fun j hj => by
      have a1 := hk j (by omega)
      have a2 := hmin j hj
      simp only [ExitsL, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨a1, a2⟩
    obtain ⟨-, g₁, q₁⟩ := enemy_loop δ t hpre j₁ hE
    have hraw := (q₁ (by rw [hj₁]; rfl)).1
    have hlp : LoadPre (Inv e) r (Mach.run j₁ t).core := ⟨t.core, hs, hP, hraw, hj₁⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj₁k
    have hk₂ : ∀ j, j < d → pcAt (Mach.run j₁ t) j ≠ 0xAF10 := fun j hj => by
      rw [← pcAt_add]; exact hk _ (by omega)
    obtain ⟨b₂, g₂, q₂⟩ := hL δ (Mach.run j₁ t) hlp d hk₂
    refine ⟨by rw [Smb.Mach.mach_run_add]; exact b₂, fun j hj => ?_, fun hb => ?_⟩
    · rcases Nat.lt_or_ge j j₁ with hlt | hge
      · exact ⟨(g₁ j hlt).1, hD _ (g₁ j hlt).2⟩
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨gg, dd⟩ := g₂ u (by omega)
        exact ⟨(good_add t j₁ u).2 gg, by rw [pcAt_add]; exact dd⟩
    · rw [pcAt_add] at hb
      obtain ⟨o, ho, hst⟩ := q₂ hb
      rw [Smb.Mach.mach_run_add]
      exact ⟨o, List.mem_append_right _ ho, hst⟩
  · have hE : ∀ j, j < k → ExitsL (pcAt t j) = false := fun j hj => by
      have a1 := hk j hj
      have a2 : pcAt t j ≠ 0xC1D5 := fun h => hhit ⟨j, by omega, h⟩
      simp only [ExitsL, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨a1, a2⟩
    obtain ⟨b₁, g₁, q₁⟩ := enemy_loop δ t hpre k hE
    refine ⟨b₁, fun j hj => ⟨(g₁ j hj).1, hD _ (g₁ j hj).2⟩, fun hb => ?_⟩
    have hraw := (q₁ (by rw [hb]; rfl)).1
    have hpc : (Mach.run k t).core.p.regs.pc = 0xAF10 := hb
    have hout := (loopOut_of hraw).1 hpc
    have hkeep := raw_keep hraw hpc
    have hinv : Inv e (Mach.run k t).core.p.ram :=
      hK _ _ hs.inv hP (fun a ha => hkeep a ha) hout.2.2
    have hfrm : FrameOk 0xF9 (Mach.run k t).core.p.ram := by
      intro x hx
      rw [show frameS 0xF9 = [(0x1FA, 0x77), (0x1FB, 0x81)] from rfl] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hkeep _ keptL_frame.1]; exact hs.frm (0x1FA, 0x77) (by decide)
      · rw [hkeep _ keptL_frame.2]; exact hs.frm (0x1FB, 0x81) (by decide)
    rcases hout.2.1 with ha | ha
    · exact ⟨(r, e), by simp [loopOuts], raw_at hraw hpc, ha.trans hs.agree, hinv, hfrm⟩
    · exact ⟨(withPair r (pairOf r), e), by simp [loopOuts, Smb.Exec.Play.withPair_eq, Smb.Exec.Play.pairOf_eq], raw_at hraw hpc,
        ha.trans (agreeM_withPair hs.agree), hinv, hfrm⟩

/-- Two rows of a piece, split on a condition of the machine state at entry. -/
theorem run_rows {P C : Plan.Core → Prop} {V : List UInt16} {b : UInt16} {α : Type} {L₁ L₂ : List α}
    {S : α → Plan.Core → Prop}
    (h₁ : Run (fun c => P c ∧ C c) V b (fun c => ∃ o ∈ L₁, S o c))
    (h₂ : Run (fun c => P c ∧ ¬ C c) V b (fun c => ∃ o ∈ L₂, S o c)) :
    Run P V b (fun c => ∃ o ∈ L₁ ++ L₂, S o c) := by
  classical
  intro δ _ t hp k hk
  by_cases hc : C t.core
  · obtain ⟨b1, g, q⟩ := h₁ δ t ⟨hp, hc⟩ k hk
    exact ⟨b1, g, fun e => let ⟨o, ho, hs⟩ := q e; ⟨o, List.mem_append_left _ ho, hs⟩⟩
  · obtain ⟨b1, g, q⟩ := h₂ δ t ⟨hp, hc⟩ k hk
    exact ⟨b1, g, fun e => let ⟨o, ho, hs⟩ := q e; ⟨o, List.mem_append_right _ ho, hs⟩⟩

end Smb.Sim

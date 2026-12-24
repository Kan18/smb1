import Smb.Sim.Timer.Loop
import Smb.Sim.Writer.StatusLeaf

/-!
# `RunGameTimer`'s tick path as a clean-run staged piece (`$AF35` → `$AF38`, S = `$F9`)

The piece `$AF35` → `$8F06` (`tTick`, on `nrun`, lifted by `ms_run`), then the W6 `w6C_8F06 lim1 lim2` from
`$8F06` (S = `$F7`, return bytes `$37`/`$AF`, `w6_gameTimer_ret`) back to `$AF38`. The model function is
`gameTimerApply`; `$137 = $138 = 0` is needed at entry (`hP`) and holds at exit (`EraseDMods`).

Changed cells below `$800` (`gtF`): `$00`, `$02`, `$03`, `$0300`-`$033F`, `$01F5`-`$01F9` (the stack), `$0133`-
`$0139` (digit modifiers), `$07F5`-`$07FA` (digits), `$0787`, `$00FC` (the hurry-up music, `$40`, or kept).
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Committed
open Smb.Model.Play (dmDig clockTick clockZero gameTimerApply)

variable {δ : Type} [Device δ]

/-- The cells the piece may change. -/
def gtF (a : UInt16) : Bool :=
  a == 0 || a == 2 || a == 3 || (0x300 ≤ a && a ≤ 0x33F) || (0x1F5 ≤ a && a ≤ 0x1F9) || (0x133 ≤ a && a ≤ 0x139) ||
  (0x7F5 ≤ a && a ≤ 0x7FA) || a == 0x787 || a == 0xFC

theorem gtF_mcell (a : UInt16) (h : gtF a = true) (hm : Mcell a = true) :
    a = 0x787 ∨ a = 0x7F8 ∨ a = 0x7F9 ∨ a = 0x7FA := by
  revert h hm; simp only [gtF, Mcell]; bv_decide

/-! ## The RAM after `tTick` -/

theorem hurryR_other (R : Ram) (i : UInt16) (h : i ≠ 0xFC) : hurryR R i = R i := by
  unfold hurryR; split
  · simp [upd, h]
  · rfl

theorem eraseR_other (R : Ram) (i : UInt16) (h : i < 0x133 ∨ 0x139 < i) : eraseR R i = R i := by
  have n : ∀ c : UInt16, 0x133 ≤ c → c ≤ 0x139 → i ≠ c := by
    intro c a b e; subst e
    rcases h with h | h
    · exact absurd (UInt16.lt_of_lt_of_le h a) (UInt16.lt_irrefl _)
    · exact absurd (UInt16.lt_of_le_of_lt b h) (UInt16.lt_irrefl _)
  simp only [eraseR, upd, n 0x133 (by decide) (by decide), n 0x134 (by decide) (by decide), n 0x135 (by decide) (by decide),
    n 0x136 (by decide) (by decide), n 0x137 (by decide) (by decide), n 0x138 (by decide) (by decide),
    n 0x139 (by decide) (by decide), ite_false]

theorem tickR_other (R : Ram) (i : UInt16) (h1 : i < 0x133 ∨ 0x139 < i) (h2 : i < 0x7F5 ∨ 0x7FA < i)
    (h3 : i ≠ 0x787) (h4 : i ≠ 0xFC) (h5 : i < 0x1F6 ∨ 0x1F9 < i) : tickR R i = R i := by
  have n : ∀ c : UInt16, 0x1F6 ≤ c → c ≤ 0x1F9 → i ≠ c := by
    intro c a b e; subst e
    rcases h5 with h | h
    · exact absurd (UInt16.lt_of_lt_of_le h a) (UInt16.lt_irrefl _)
    · exact absurd (UInt16.lt_of_le_of_lt b h) (UInt16.lt_irrefl _)
  have n139 : i ≠ 0x139 := by
    intro e; subst e; rcases h1 with h | h <;> revert h <;> decide
  unfold tickR
  rw [eraseR_other _ _ h1, tLoopR_other _ _ h1 h2]
  simp only [upd, n 0x1F6 (by decide) (by decide), n 0x1F7 (by decide) (by decide), n139, h3, ite_false]
  rw [hurryR_other _ _ h4]
  simp only [upd, n 0x1F8 (by decide) (by decide), n 0x1F9 (by decide) (by decide), ite_false]

theorem tickR_vals (R : Ram) (h7 : R 0x137 = 0) (h8 : R 0x138 = 0) :
    tickR R 0x787 = 0x18 ∧ tickR R 0x137 = 0 ∧ tickR R 0x138 = 0 ∧ tickR R 0x1F8 = 0x37 ∧ tickR R 0x1F9 = 0xAF ∧
    tickR R 0x7FA = (clockTick (R 0x7F8) (R 0x7F9) (R 0x7FA)).2.2 ∧
    tickR R 0x7F9 = (clockTick (R 0x7F8) (R 0x7F9) (R 0x7FA)).2.1 ∧
    tickR R 0x7F8 = (clockTick (R 0x7F8) (R 0x7F9) (R 0x7FA)).1 ∧
    (tickR R 0xFC = R 0xFC ∨ tickR R 0xFC = 0x40) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tickR; rw [eraseR_other _ _ (by decide), tLoopR_other _ _ (by decide) (by decide)]; simp [upd]
  · simp [tickR, eraseR, upd]
  · simp [tickR, eraseR, upd]
  · unfold tickR; rw [eraseR_other _ _ (by decide), tLoopR_other _ _ (by decide) (by decide)]
    simp only [upd]; simp only [show ¬ ((0x1F8 : UInt16) = 0x1F6) by decide, show ¬ ((0x1F8 : UInt16) = 0x1F7) by decide,
      show ¬ ((0x1F8 : UInt16) = 0x139) by decide, show ¬ ((0x1F8 : UInt16) = 0x787) by decide, ite_false]
    rw [hurryR_other _ _ (by decide)]; simp [upd]
  · unfold tickR; rw [eraseR_other _ _ (by decide), tLoopR_other _ _ (by decide) (by decide)]
    simp only [upd]; simp only [show ¬ ((0x1F9 : UInt16) = 0x1F6) by decide, show ¬ ((0x1F9 : UInt16) = 0x1F7) by decide,
      show ¬ ((0x1F9 : UInt16) = 0x139) by decide, show ¬ ((0x1F9 : UInt16) = 0x787) by decide, ite_false]
    rw [hurryR_other _ _ (by decide)]; simp [upd]
  · unfold tickR clockTick
    rw [eraseR_other _ _ (by decide)]
    simp (disch := decide) only [tLoopR, passA_other, passA_da, passA_ca, upd_same, upd_other, hurryR_other]
  · unfold tickR clockTick
    rw [eraseR_other _ _ (by decide)]
    simp (disch := decide) only [tLoopR, passA_other, passA_da, passA_ca, upd_same, upd_other, hurryR_other, h8,
      UInt8.zero_add]
  · unfold tickR clockTick
    rw [eraseR_other _ _ (by decide)]
    simp (disch := decide) only [tLoopR, passA_other, passA_da, passA_ca, upd_same, upd_other, hurryR_other, h7, h8,
      UInt8.zero_add]
  · unfold tickR; rw [eraseR_other _ _ (by decide), tLoopR_other _ _ (by decide) (by decide)]
    simp (disch := decide) only [upd_other]
    unfold hurryR; split
    · right; simp [upd]
    · left; simp [upd]

/-! ## Run-piece helpers -/

theorem RunC.exR {A B : Ram → Plan.Core → Prop} {V : List UInt16} {b : UInt16}
    (h : ∀ x, RunC (A x) V b (B x)) : RunC (fun c => ∃ x, A x c) V b (fun c => ∃ x, B x c) := by
  intro δ _ t ⟨x, hp⟩ k hk hcl
  obtain ⟨b1, g, d, q⟩ := h x δ t hp k hk hcl
  exact ⟨b1, g, d, fun e => ⟨x, q e⟩⟩

theorem RunC.andK {K : Prop} {P Q : Plan.Core → Prop} {V : List UInt16} {b : UInt16} (h : K → RunC P V b Q) :
    RunC (fun c => K ∧ P c) V b (fun c => K ∧ Q c) := by
  intro δ _ t ⟨h0, hp⟩ k hk hcl
  obtain ⟨b1, g, d, q⟩ := h h0 δ t hp k hk hcl
  exact ⟨b1, g, d, fun e => ⟨h0, q e⟩⟩

/-- Non-boundary PCs may be dropped from the visit list. -/
theorem RunC.domV {P Q : Plan.Core → Prop} {V W : List UInt16} {b : UInt16} (h : RunC P V b Q)
    (hVW : (V.all fun a => !Bnd a || W.contains a) = true) : RunC P W b Q := by
  intro δ _ t hp k hk hcl
  obtain ⟨b1, g, d, q⟩ := h δ t hp k hk hcl
  refine ⟨b1, g, fun j hj => ?_, q⟩
  rcases d j hj with e | e
  · left
    simp only [dV, Bool.or_eq_true, Bool.not_eq_true'] at e ⊢
    rcases e with e | e
    · exact Or.inl e
    · have := List.all_eq_true.mp hVW _ (List.contains_iff_mem.mp e)
      simpa using this
  · exact Or.inr e

theorem inGT_dom (a : UInt16) (h : inGT a = true) : dV [0xAF35] a = true ∧ a ≠ 0x8F06 := by
  have hall : bndList.all (fun b => !(inGT b) || b == 0xAF35) = true := by decide
  constructor
  · cases hb : Bnd a
    · simp [dV, hb]
    · simp only [Bnd, List.contains_iff_mem] at hb
      have := List.all_eq_true.mp hall a hb
      simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      subst this; decide
  · intro e; subst e; revert h; decide

theorem gtF_false {a : UInt16} (h : gtF a = false) :
    (a < 0x133 ∨ 0x139 < a) ∧ (a < 0x7F5 ∨ 0x7FA < a) ∧ a ≠ 0x787 ∧ a ≠ 0xFC ∧ (a < 0x1F6 ∨ 0x1F9 < a) := by
  revert h; simp only [gtF]; bv_decide

/-- What W6's frame needs, for a cell outside `gtF` or one of the four model cells it writes. -/
theorem w6fr {a : UInt16}
    (h : gtF a = false ∨ a = 0x787 ∨ a = 0x7F8 ∨ a = 0x7F9 ∨ a = 0x7FA ∨ a = 0xFC ∨ a = 0x137 ∨ a = 0x138) :
    (a.toNat < 0x300 ∨ 0x33F < a.toNat) ∧ a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 3 ∧
    ¬ (a = stkW 0xF7 ∨ a = stkW (0xF7 + -1) ∨ a = stkW (0xF7 + -2)) := by
  have e1 : stkW 0xF7 = 0x1F7 := by decide
  have e2 : stkW (0xF7 + -1) = 0x1F6 := by decide
  have e3 : stkW (0xF7 + -2) = 0x1F5 := by decide
  rw [e1, e2, e3]
  have hb : (a < 0x300 ∨ 0x33F < a) ∧ a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 3 ∧ ¬ (a = 0x1F7 ∨ a = 0x1F6 ∨ a = 0x1F5) := by
    revert h; simp only [gtF]; bv_decide
  refine ⟨?_, hb.2⟩
  rcases hb.1 with h | h
  · left; exact UInt16.lt_iff_toNat_lt.mp h
  · right; exact UInt16.lt_iff_toNat_lt.mp h

/-! ## The piece -/

/-- What the first piece keeps of its start state `x`. -/
def GtK (I : Ram → Prop) (r x : Ram) : Prop :=
  I x ∧ AgreeM x r ∧ FrameOk 0xF9 x ∧ x 0x137 = 0 ∧ x 0x138 = 0

/-- `$AF35` → `$8F06`. -/
theorem gt1 {I : Ram → Prop} (lim1 lim2 : Nat) (hl1 : lim1 ≤ 0x400) (hl2 : lim2 ≤ 0x400)
    (hP : ∀ x, I x → Committed lim1 lim2 x ∧ x 0x137 = 0 ∧ x 0x138 = 0) (r : Ram)
    (h0 : r 0x770 ≠ 0) (h1 : 8 ≤ r 0x0E) (h2 : r 0x0E ≠ 0x0B) (h3 : r 0xB5 < 2) (h4 : r 0x787 = 0)
    (hz : r 0x7F8 ||| r 0x7F9 ||| r 0x7FA ≠ 0) :
    RunC (Stage I r 0xAF35 0xF9) [0xAF35] 0x8F06
      (fun c => ∃ x, GtK I r x ∧ W6Pre 0x8F06 0xF7 0x37 0xAF lim1 lim2 (tickR x) c) := by
  intro δ _ t hp k hk hcl
  have hat := hp.here
  have ag : ∀ i, Mcell i = true → t.p.ram i = r i := hp.agree
  obtain ⟨N, p', f', hrun⟩ := tTick t.p.prg (TC_of_code hat.code) t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p
    t.p.ram hat.i (by rw [ag _ (by decide)]; exact h0) (by rw [ag _ (by decide)]; exact h1)
    (by rw [ag _ (by decide)]; exact h2) (by rw [ag _ (by decide)]; exact h3) (by rw [ag _ (by decide)]; exact h4)
    (by rw [ag 0x7F8 (by decide), ag 0x7F9 (by decide), ag 0x7FA (by decide)]; exact hz)
  obtain ⟨hm, hall⟩ := ms_run N (ms_of_at hat) hrun
  have hN : pcAt t N = 0x8F06 := by unfold pcAt; rw [hm.regs]
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc hN)
  refine ⟨?_, fun j hj => (hall j (by omega)).1, fun j hj => ?_, fun hpc => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hm.bad
  · rcases Nat.lt_or_eq_of_le (Nat.le_trans hj hkN) with h | h
    · exact Or.inl (inGT_dom _ (hall j h).2.1).1
    · right; rw [h]; exact hN
  · have : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd hpc (inGT_dom _ (hall k h).2.1).2
      · exact h
    subst this
    obtain ⟨hc, h7, h8⟩ := hP _ hp.inv
    have tv := tickR_vals t.p.ram h7 h8
    refine ⟨t.p.ram, ⟨hp.inv, hp.agree, hp.frm, h7, h8⟩, at_of_ms hat hm f', hm.ram, ?_, ?_, ?_⟩
    · refine committed_keep hl1 hl2 (fun a ha hb => ?_) hc
      exact tickR_other _ _ (Or.inr (by revert ha hb; bv_decide)) (Or.inl (by revert ha hb; bv_decide))
        (by revert ha hb; bv_decide) (by revert ha hb; bv_decide) (Or.inr (by revert ha hb; bv_decide))
    · rw [show stkR 0xF7 1 = 0x1F8 by decide]; exact tv.2.2.2.1
    · rw [show stkR 0xF7 2 = 0x1F9 by decide]; exact tv.2.2.2.2.1

/-- **The tick path as a clean staged piece**: `RunGameTimer` from `$AF35` to `$AF38` (S = `$F9`) with model function
`gameTimerApply`, when the gate is open and the clock is not 000. -/
theorem stSegC_gameTimer {I : Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x400) (hP : ∀ x, I x → Committed lim1 lim2 x ∧ x 0x137 = 0 ∧ x 0x138 = 0)
    (hK : ∀ x y, I x → Committed lim1 lim2 y → (∀ a : UInt16, a < 0x800 → gtF a = false → y a = x a) →
      (y 0xFC = x 0xFC ∨ y 0xFC = 0x40) → y 0x137 = 0 → y 0x138 = 0 → I y)
    (r : Ram) (h0 : r 0x770 ≠ 0) (h1 : 8 ≤ r 0x0E) (h2 : r 0x0E ≠ 0x0B) (h3 : r 0xB5 < 2) (h4 : r 0x787 = 0)
    (hz : r 0x7F8 ||| r 0x7F9 ||| r 0x7FA ≠ 0) :
    StSegC I r 0xAF35 0xF9 (gameTimerApply r) 0xAF38 0xF9 := by
  have p1 := gt1 (I := I) lim1 lim2 (by omega) hl2 hP r h0 h1 h2 h3 h4 hz
  have p2 : ∀ x, RunC (fun c => GtK I r x ∧ W6Pre 0x8F06 0xF7 0x37 0xAF lim1 lim2 (tickR x) c) [] 0xAF38
      (fun c => GtK I r x ∧ W6Post 0xAF38 0xF7 lim1 lim2 (tickR x)
        (fun b => b = stkW 0xF7 ∨ b = stkW (0xF7 + -1) ∨ b = stkW (0xF7 + -2)) c) := by
    intro x
    refine RunC.andK fun _ => ?_
    have w := w6C_8F06 lim1 lim2 hl0 hl1 hl2 0xF7 0x37 0xAF (tickR x) w6_gameTimer_ret.2.2.1
      w6_gameTimer_ret.2.2.2 (by rw [w6_gameTimer_ret.1]; exact w6_gameTimer_ret.2.1)
    rw [w6_gameTimer_ret.1] at w
    exact w
  have p := Reader.RunC.domV (W := [0xAF35, 0xAF38]) (Smb.Sim.RunC.then p1 (Reader.RunC.exR p2)) (by decide)
  refine Smb.Sim.RunC.post p fun c ⟨x, ⟨hI, hag, hfr, h7, h8⟩, hat, hcm, hw⟩ => ?_
  have tv := tickR_vals x h7 h8
  have yv : ∀ a, (gtF a = false ∨ a = 0x787 ∨ a = 0x7F8 ∨ a = 0x7F9 ∨ a = 0x7FA ∨ a = 0xFC ∨ a = 0x137 ∨
      a = 0x138) → c.p.ram a = tickR x a := by
    intro a ha
    obtain ⟨q1, q2, q3, q4, q5⟩ := w6fr ha
    exact hw a q1 q2 q3 q4 q5
  have yo : ∀ a, gtF a = false → c.p.ram a = x a := by
    intro a ha
    obtain ⟨g1, g2, g3, g4, g5⟩ := gtF_false ha
    rw [yv a (Or.inl ha)]; exact tickR_other x a g1 g2 g3 g4 g5
  have e2 : (0xF7 : UInt8) + 2 = 0xF9 := by decide
  rw [e2] at hat
  refine ⟨hat, fun i hi => ?_, ?_, fun e he => ?_⟩
  · show c.p.ram i = gameTimerApply r i
    have xr : ∀ j, Mcell j = true → x j = r j := hag
    cases hg : gtF i
    · have ⟨_, _, g3, _, _⟩ := gtF_false hg
      have n8 : i ≠ 0x7F8 := by intro e; subst e; revert hg; decide
      have n9 : i ≠ 0x7F9 := by intro e; subst e; revert hg; decide
      have nA : i ≠ 0x7FA := by intro e; subst e; revert hg; decide
      rw [yo i hg, Smb.Model.Play.gameTimerApply_keep r g3 n8 n9 nA]; exact xr i hi
    · rcases gtF_mcell i hg hi with rfl | rfl | rfl | rfl
      · rw [yv _ (by simp), tv.1]; simp [gameTimerApply]
      · rw [yv _ (by simp), tv.2.2.2.2.2.2.2.1, xr 0x7F8 (by decide), xr 0x7F9 (by decide), xr 0x7FA (by decide)]
        simp [gameTimerApply]
      · rw [yv _ (by simp), tv.2.2.2.2.2.2.1, xr 0x7F8 (by decide), xr 0x7F9 (by decide), xr 0x7FA (by decide)]
        simp [gameTimerApply]
      · rw [yv _ (by simp), tv.2.2.2.2.2.1, xr 0x7F8 (by decide), xr 0x7F9 (by decide), xr 0x7FA (by decide)]
        simp [gameTimerApply]
  · refine hK x c.p.ram hI hcm (fun a _ ha => yo a ha) ?_ ?_ ?_
    · rw [yv 0xFC (by simp)]; rcases tv.2.2.2.2.2.2.2.2 with e | e
      · exact Or.inl e
      · exact Or.inr e
    · rw [yv 0x137 (by simp)]; exact tv.2.1
    · rw [yv 0x138 (by simp)]; exact tv.2.2.1
  · have hx := hfr e he
    simp only [frameS] at he
    simp only [show ¬ ((0xF9 : UInt8) = 0xF5) by decide, show ¬ ((0xF9 : UInt8) = 0xF7) by decide, ite_false,
      ite_true, List.mem_cons, List.mem_nil_iff, or_false] at he
    show c.p.ram e.1 = e.2
    rcases he with rfl | rfl
    · rw [yo _ (by decide)]; exact hx
    · rw [yo _ (by decide)]; exact hx

end Smb.Sim.Reader

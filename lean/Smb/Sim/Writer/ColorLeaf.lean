import Smb.Sim.Writer.ColorRun
import Smb.Sim.Writer.StatusLeaf

/-!
# W4 (`ColorRotation`, the `jsr` at `$AF38`) as a staged piece keeping `Committed`

Two forms of the same leaf, for `Hyps.colorRot` (`$AF38` → `$AF3B`, S = `$F9`):

* `stage_colorRot`: `StSeg2 I I' r 0xAF38 0xF9 r 0xAF3B 0xF9`, for `$37 ≤ lim1 ≤ $3E`. No `Clean` needed: the
  routine's own guard (`$0300 < $31`) bounds the new offset by `$37`.
* `stageC_colorRot`: the same as a clean-run piece (`RunC`, `StSegC`'s shape), for `$34 ≤ lim1 ≤ $3E`. The new
  offset is bounded by `cleanRam` at the return (`$0300 ≤ $34`).

Both take `hP : ∀ x, I x → Committed lim1 lim2 x` and a keeps obligation `hK : ∀ x y, I x → Committed lim1 lim2 y →
(∀ a < $800, crF a = false → y a = x a) → I' y`, like `stage_updateScreen`. `crF`: `$00`, `$06D4`, `$01F8`, `$01F9`,
`$0300`-`$0338`. `lim2 ≤ $390` because the rotation counter `$06D4` lies in buffer 2's window.

`crF_mcell`/`w6_mcell`: neither leaf's changed cells are model cells (`Mcell`).
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Committed

variable {δ : Type} [Device δ]

/-- The cells the call may change. -/
def crF (a : UInt16) : Bool :=
  a == 0 || a == 0x6D4 || a == 0x1F8 || a == 0x1F9 || (0x300 ≤ a && a ≤ 0x338)

theorem crF_mcell (a : UInt16) (h : crF a = true) : Mcell a = false := by
  revert h; simp only [crF, Mcell]; bv_decide

/-- W6's changed cells (`$00`, `$02`, `$03`, `$01F5`-`$01F7`, `$0300`-`$033F`) are not model cells. -/
theorem w6_mcell (a : UInt16) (h : a = 0 ∨ a = 2 ∨ a = 3 ∨ (0x1F5 ≤ a ∧ a ≤ 0x1F7) ∨ (0x300 ≤ a ∧ a ≤ 0x33F)) :
    Mcell a = false := by
  revert h; simp only [Mcell]; bv_decide

theorem inCR_dom (a : UInt16) (h : inCR a = true) : dV [0xAF38, 0xAF3B] a = true ∧ a ≠ 0xAF3B := by
  have hall : bndList.all (fun b => !(0x89E1 ≤ b && b ≤ 0x8A38)) = true := by decide
  simp only [inCR, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, fun e => by subst e; revert h; decide⟩
    cases hb : Bnd a
    · simp [dV, hb]
    · simp only [Bnd, List.contains_iff_mem] at hb
      have := List.all_eq_true.mp hall a hb
      simp [h] at this

/-- The call on `Mach`, every path: back at `$AF3B`, S = `$F9`, RAM as `CROut` says. -/
theorem crMach (t : Plan.Mach δ) (hat : At 0xAF38 0xF9 t.core) :
    ∃ N, pcAt t N = 0xAF3B ∧ (Plan.Mach.run N t).p.bad = false ∧
      (∀ j, j < N → Good t j ∧ inCR (pcAt t j) = true ∧ (Plan.Mach.run j t).p.bad = false) ∧
      At 0xAF3B 0xF9 (Plan.Mach.run N t).core ∧ CROut t.p.ram (Plan.Mach.run N t).p.ram := by
  obtain ⟨N, a', x', y', p', R', hi', hrun, hw⟩ :=
    crRun t.p.prg (CR_of_code hat.code) (CJ_of_code hat.code) t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram
      hat.i
  obtain ⟨hm, hall⟩ := ms_run N (ms_of_at hat) hrun
  refine ⟨N, by unfold pcAt; rw [hm.regs], hm.bad, hall, at_of_ms hat hm hi', by rw [hm.ram]; exact hw⟩

/-- The new offset is `o + 7` with `o < $31`, or unchanged. -/
theorem crOut_300 {R R' : Ram} (hw : CROut R R') : R' 0x300 = R 0x300 ∨ (R' 0x300).toNat ≤ 0x37 := by
  rcases hw with hn | ⟨ho, e300, -⟩
  · exact Or.inl (hn _ (by decide) (by decide))
  · right; rw [e300]
    have := UInt8.lt_iff_toNat_lt.mp ho
    simp [UInt8.toNat_add] at this ⊢; omega

theorem crOut_frame {R R' : Ram} (hw : CROut R R') (a : UInt16) (ha : crF a = false) : R' a = R a := by
  simp only [crF, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at ha
  obtain ⟨⟨⟨⟨a0, a6⟩, a8⟩, a9⟩, ab⟩ := ha
  rcases hw with hn | ⟨ho, -, -, -, -, hfr⟩
  · exact hn a a8 a9
  · have oN := UInt8.lt_iff_toNat_lt.mp ho
    simp at oN
    have hb : a.toNat < 0x300 ∨ 0x338 < a.toNat := by
      rcases ab with h | h
      · left; have := UInt16.lt_iff_toNat_lt.mp (UInt16.not_le.mp h); simpa using this
      · right; have := UInt16.lt_iff_toNat_lt.mp (UInt16.not_le.mp h); simpa using this
    exact hfr a a0 a6 (ne_of_nat (by simp; omega)) a8 a9 (by omega)

/-- The staged post from the call's result. -/
theorem stage_post {I I' : Ram → Prop} {r : Ram} {t : Plan.Mach δ} {N : Nat} (hp : Stage I r 0xAF38 0xF9 t.core)
    (hat : At 0xAF3B 0xF9 (Plan.Mach.run N t).core) (hw : CROut t.p.ram (Plan.Mach.run N t).p.ram)
    (hI : I' (Plan.Mach.run N t).p.ram) : Stage I' r 0xAF3B 0xF9 (Plan.Mach.run N t).core := by
  refine ⟨hat, fun i hi => ?_, hI, fun e he => ?_⟩
  · have hf : crF i = false := by
      cases h : crF i
      · rfl
      · rw [crF_mcell i h] at hi; cases hi
    show (Plan.Mach.run N t).p.ram i = r i
    rw [crOut_frame hw i hf]; exact hp.agree i hi
  · have h2 := hp.frm e he
    simp only [frameS] at he
    simp only [show ¬ ((0xF9 : UInt8) = 0xF5) by decide, show ¬ ((0xF9 : UInt8) = 0xF7) by decide, ite_false,
      ite_true, List.mem_cons, List.mem_nil_iff, or_false] at he
    show (Plan.Mach.run N t).p.ram e.1 = e.2
    rcases he with rfl | rfl
    · rw [crOut_frame hw _ (by decide)]; exact h2
    · rw [crOut_frame hw _ (by decide)]; exact h2

/-- **`ColorRotation` as a staged segment**, the guard giving the room (`$37 ≤ lim1`). -/
theorem stage_colorRot {I I' : Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x37 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x390) (hP : ∀ x, I x → Committed lim1 lim2 x)
    (hK : ∀ x y, I x → Committed lim1 lim2 y → (∀ a : UInt16, a < 0x800 → crF a = false → y a = x a) → I' y)
    (r : Ram) : StSeg2 I I' r 0xAF38 0xF9 r 0xAF3B 0xF9 := by
  intro δ _ t hp k hk
  obtain ⟨N, hpc, hb, hall, hat, hw⟩ := crMach t hp.here
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc hpc)
  refine ⟨?_, fun j hj => ⟨(hall j (by omega)).1, (inCR_dom _ (hall j (by omega)).2.1).1⟩, fun hpk => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hb
  · have : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd hpk (inCR_dom _ (hall k h).2.1).2
      · exact h
    subst this
    have hx := hP _ hp.inv
    have hlim : ((Plan.Mach.run k t).p.ram 0x300).toNat ≤ lim1 := by
      rcases crOut_300 hw with e | e
      · rw [e]; exact hx.1.2
      · omega
    exact stage_post hp hat hw (hK _ _ hp.inv (committed_cr hx hl1 hl2 hw hlim)
      (fun a _ ha => crOut_frame hw a ha))

/-- **`ColorRotation` as a clean-run piece** (`StSegC`'s shape), `cleanRam` giving the room (`$34 ≤ lim1`). -/
theorem stageC_colorRot {I I' : Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x390) (hP : ∀ x, I x → Committed lim1 lim2 x)
    (hK : ∀ x y, I x → Committed lim1 lim2 y → (∀ a : UInt16, a < 0x800 → crF a = false → y a = x a) → I' y)
    (r : Ram) : RunC (Stage I r 0xAF38 0xF9) [0xAF38, 0xAF3B] 0xAF3B (Stage I' r 0xAF3B 0xF9) := by
  intro δ _ t hp k hk hcl
  obtain ⟨N, hpc, hb, hall, hat, hw⟩ := crMach t hp.here
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc hpc)
  refine ⟨?_, fun j hj => (hall j (by omega)).1, fun j hj => ?_, fun hpk => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hb
  · rcases Nat.lt_or_eq_of_le (Nat.le_trans hj hkN) with h | h
    · exact Or.inl (inCR_dom _ (hall j h).2.1).1
    · right; rw [h]; exact hpc
  · have : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd hpk (inCR_dom _ (hall k h).2.1).2
      · exact h
    subst this
    have hx := hP _ hp.inv
    have hc := clean_300 (hcl k (Nat.le_refl _))
    exact stage_post hp hat hw (hK _ _ hp.inv (committed_cr hx hl1 hl2 hw (by omega))
      (fun a _ ha => crOut_frame hw a ha))

/-- `Hyps.colorRot`'s type, as it stands (`StSeg`), for an invariant that carries `Committed lim1 lim2` with
`$37 ≤ lim1`. -/
theorem stSeg_colorRot {Inv : Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x37 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x390) (hP : ∀ x, Inv x → Committed lim1 lim2 x)
    (hK : ∀ x y, Inv x → Committed lim1 lim2 y → (∀ a : UInt16, a < 0x800 → crF a = false → y a = x a) → Inv y) :
    ∀ r, StSeg Inv r 0xAF38 0xF9 r 0xAF3B 0xF9 :=
  fun r => stage_colorRot lim1 lim2 hl0 hl1 hl2 hP hK r

/-- `Hyps.colorRot` as a clean piece (`StSegC`), for `$34 ≤ lim1`. -/
theorem stSegC_colorRot {Inv : Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x390) (hP : ∀ x, Inv x → Committed lim1 lim2 x)
    (hK : ∀ x y, Inv x → Committed lim1 lim2 y → (∀ a : UInt16, a < 0x800 → crF a = false → y a = x a) → Inv y) :
    ∀ r, StSegC Inv r 0xAF38 0xF9 r 0xAF3B 0xF9 :=
  fun r => stageC_colorRot lim1 lim2 hl0 hl1 hl2 hP hK r

end Smb.Sim.Reader

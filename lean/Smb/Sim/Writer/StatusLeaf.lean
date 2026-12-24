import Smb.Sim.Writer.StatusRun
import Smb.Sim.RunC

/-!
# W6 (`PrintStatusBarNumbers` `$8F06`, `OutputNumbers` `$8F11`) as clean-run pieces keeping `Committed`

`w6_8F06` and `w6_8F11` are `RunC` pieces (`Smb.Sim.RunC`, the form `gameTimer` segment is stated in):
from the entry with `S = s` and the return address `ret - 1` on the stack at `S + 1`/`S + 2`, the run returns to
`ret` with `S = s + 2`, for every device, never `bad`, every instruction good and inside `$8F06`-`$8F5E`.
`Committed lim1 lim2` holds before and after. Below `$800` only `$00` (`$8F06` only), `$02`, `$03`, `$0300`-`$033F`
and the stack cells the routine pushes change.

The room for the record: the new offset is bounded by `cleanRam` at the state where the run reaches `ret`
(`$0300 ≤ $34`, the no-overflow assumption `RunC` carries), with `$34 ≤ lim1 ≤ $3E`. Selectors of 6 and up
write nothing.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Committed

variable {δ : Type} [Device δ]

theorem inW6_out (a : UInt16) (h : inW6 a = true) : Bnd a = false := by
  have hall : bndList.all (fun b => !inW6 b) = true := by decide
  cases hb : Bnd a
  · rfl
  · simp only [Bnd, List.contains_iff_mem] at hb
    have := List.all_eq_true.mp hall a hb
    simp [h] at this

/-- A run of `N` instructions that stays in `D` (off the boundaries, never at `ret`) and ends at `ret` is a
`RunC` piece; the postcondition may use `cleanRam` at the end. -/
theorem runC_of {P Q : Plan.Core → Prop} {ret : UInt16} {D : UInt16 → Bool}
    (hD : ∀ a, D a = true → Bnd a = false ∧ a ≠ ret)
    (h : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), P t.core → ∃ N, pcAt t N = ret ∧
      (Plan.Mach.run N t).p.bad = false ∧
      (∀ j, j < N → Good t j ∧ D (pcAt t j) = true ∧ (Plan.Mach.run j t).p.bad = false) ∧
      (cleanRam (Plan.Mach.run N t).p.ram = true → Q (Plan.Mach.run N t).core)) :
    RunC P [] ret Q := by
  intro δ _ t hp k hk hcl
  obtain ⟨N, hN, hbN, hall, hq⟩ := h δ t hp
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc hN)
  refine ⟨?_, fun j hj => (hall j (by omega)).1, fun j hj => ?_, fun hpc => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hbN
  · rcases Nat.lt_or_eq_of_le (Nat.le_trans hj hkN) with h | h
    · left; simp [dV, (hD _ (hall j h).2.1).1]
    · right; rw [h]; exact hN
  · have : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd hpc (hD _ (hall k h).2.1).2
      · exact h
    subst this
    exact hq (hcl k (Nat.le_refl _))

/-- Both buffers read only `$0300`-`$0743`. -/
theorem committed_keep {lim1 lim2 : Nat} {x y : Ram} (hl1 : lim1 ≤ 0x400) (hl2 : lim2 ≤ 0x400)
    (h : ∀ a : UInt16, 0x300 ≤ a → a ≤ 0x743 → y a = x a) (hx : Committed lim1 lim2 x) : Committed lim1 lim2 y :=
  ⟨buf1_keep hl1 h hx.1, buf2_keep hl2 h hx.2⟩

/-- The new offset of a W6 pass: exact when nothing wraps. -/
theorem w6Out_300 {n s : UInt8} {R R' : Ram} (hw : W6Out n s R R') (ho : (R 0x300).toNat ≤ 0xE0) :
    (R 0x300).toNat ≤ (R' 0x300).toNat ∧ (R' 0x300).toNat ≤ (R 0x300).toNat + 9 := by
  unfold W6Out at hw; split at hw
  · rw [hw.1]; have := w6Len_bd n; simp [UInt8.toNat_add]; omega
  · subst hw; omega

/-- The frame of a W6 pass, once the new offset is known to be at most `$3C`: outside `$02`, `$03`,
`$0300`-`$033F` and the `pha` cell nothing changes. -/
theorem w6Out_frame {n s : UInt8} {R R' : Ram} (hw : W6Out n s R R') (ho : (R 0x300).toNat ≤ 0xE0)
    (hb : (R' 0x300).toNat ≤ 0x3C)
    (b : UInt16) (b2 : b ≠ 2) (b3 : b ≠ 3) (bb : b.toNat < 0x300 ∨ 0x33F < b.toNat) (bW : b ≠ stkW s) :
    R' b = R b := by
  unfold W6Out at hw; split at hw
  · obtain ⟨e300, -, -, -, hfr⟩ := hw
    have hL := w6Len_bd n
    have : (R' 0x300).toNat = (R 0x300).toNat + (w6Len n).toNat + 3 := by
      rw [e300]; simp [UInt8.toNat_add]; omega
    exact hfr b b2 b3 (ne_of_nat (by simp; omega)) bW (by omega)
  · rw [hw]

theorem pbRam_other {R : Ram} {a s : UInt8} {b : UInt16} (h0 : b ≠ 0) (h1 : b ≠ stkW s) (h2 : b ≠ stkW (s + -1)) :
    pbRam R a s b = R b := by
  simp only [pbRam, upd, if_neg h0, if_neg h1, if_neg h2]

theorem pbRam_hi {R : Ram} {a s : UInt8} {b : UInt16} (hb : 0x300 ≤ b.toNat) : pbRam R a s b = R b := by
  have := stkW_nat s; have := stkW_nat (s + -1)
  exact pbRam_other (ne_of_nat (by simp; omega)) (ne_of_nat (by omega)) (ne_of_nat (by omega))

/-- The return address `rts` goes to. -/
def retOf (lo hi8 : UInt8) : UInt16 := (lo.toUInt16 ||| hi8.toUInt16 <<< 8) + 1

/-- What both W6 pieces assume: at `pc0` with `S = s`, RAM `x` holding `Committed` and the return address. -/
def W6Pre (pc0 : UInt16) (s lo hi8 : UInt8) (lim1 lim2 : Nat) (x : Ram) (c : Plan.Core) : Prop :=
  At pc0 s c ∧ c.p.ram = x ∧ Committed lim1 lim2 x ∧ x (stkR s 1) = lo ∧ x (stkR s 2) = hi8

/-- What both W6 pieces give: back at the return address with `S = s + 2`, `Committed` again, and RAM below `$800`
unchanged outside `$0300`-`$033F`, `$02`, `$03`, `$00` and the stack cells in `W`. -/
def W6Post (ret : UInt16) (s : UInt8) (lim1 lim2 : Nat) (x : Ram) (W : UInt16 → Prop) (c : Plan.Core) : Prop :=
  At ret (s + 2) c ∧ Committed lim1 lim2 c.p.ram ∧
    ∀ b : UInt16, b.toNat < 0x300 ∨ 0x33F < b.toNat → b ≠ 0 → b ≠ 2 → b ≠ 3 → ¬ W b → c.p.ram b = x b

theorem clean_300 {R : Ram} (h : cleanRam R = true) : (R 0x300).toNat ≤ 0x34 := by
  simp only [cleanRam, Bool.and_eq_true, decide_eq_true_eq] at h
  exact UInt8.le_iff_toNat_le.mp h.1

/-- From `At`, the `MS` the pure runs start from, and the run's end as an `At`. -/
theorem ms_of_at {pc0 : UInt16} {s : UInt8} {t : Plan.Mach δ} (hat : At pc0 s t.core) :
    MS t.p.prg t ⟨pc0, t.p.regs.a, t.p.regs.x, t.p.regs.y, s, t.p.regs.p⟩ t.p.ram := by
  have hregs : t.p.regs = ⟨pc0, t.p.regs.a, t.p.regs.x, t.p.regs.y, s, t.p.regs.p⟩ := by
    have e1 : t.p.regs.pc = pc0 := hat.pc
    have e2 : t.p.regs.s = s := hat.sp
    revert e1 e2; generalize t.p.regs = r; intro e1 e2; cases r; simp_all
  exact ⟨hregs, rfl, rfl, hat.bad, hat.nmiOff⟩

theorem at_of_ms {pc0 pc : UInt16} {s s' a x y p : UInt8} {R : Ram} {t : Plan.Mach δ} {N : Nat}
    (hat : At pc0 s t.core) (hm : MS t.p.prg (Plan.Mach.run N t) ⟨pc, a, x, y, s', p⟩ R) (hi : p &&& 4 ≠ 0) :
    At pc s' (Plan.Mach.run N t).core :=
  ⟨by show (Plan.Mach.run N t).p.regs.pc = _; rw [hm.regs],
    fun b hb => by show (Plan.Mach.run N t).p.prg (b &&& 0x7FFF) = romB b; rw [hm.prg]; exact hat.code b hb,
    hm.bad, by show (Plan.Mach.run N t).p.regs.p &&& 4 ≠ 0; rw [hm.regs]; exact hi, hm.nmi,
    by show (Plan.Mach.run N t).p.regs.s = _; rw [hm.regs]⟩

/-- **W6 from `$8F11`** (`OutputNumbers`, selector `A + 1`), as a clean-run piece. -/
theorem w6C_8F11 (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x400)
    (s lo hi8 : UInt8) (x : Ram)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8)
    (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) (hret : inW6 (retOf lo hi8) = false) :
    RunC (W6Pre 0x8F11 s lo hi8 lim1 lim2 x) [] (retOf lo hi8)
      (W6Post (retOf lo hi8) s lim1 lim2 x (fun b => b = stkW s)) := by
  refine runC_of (D := inW6) (fun a ha => ⟨inW6_out a ha, fun e => by rw [e] at ha; simp [hret] at ha⟩) ?_
  intro δ _ t ⟨hat, hx, hcm, h1, h2⟩
  rw [← hx] at h1 h2 hcm
  have ho : (t.p.ram 0x300).toNat ≤ lim1 := hcm.1.2
  obtain ⟨N, a', x', y', p', R', hi', hrun, hw⟩ :=
    onRun t.p.prg (WC_of_code hat.code) t.p.regs.a t.p.regs.x t.p.regs.y s t.p.regs.p t.p.ram hat.i (by omega)
      lo hi8 h1 h2 hr1 hr2
  obtain ⟨hm, hall⟩ := ms_run N (ms_of_at hat) hrun
  refine ⟨N, by unfold pcAt; rw [hm.regs]; rfl, hm.bad, hall, fun hcl => ?_⟩
  rw [hm.ram] at hcl
  have hc := clean_300 hcl
  refine ⟨at_of_ms hat hm hi', ?_, fun b hb _ b2 b3 bW => ?_⟩
  · show Committed lim1 lim2 (Plan.Mach.run N t).p.ram
    rw [hm.ram]; exact committed_w6 hcm hl1 hl2 hw (by omega)
  show (Plan.Mach.run N t).p.ram b = x b
  rw [hm.ram, ← hx]; exact w6Out_frame hw (by omega) (by omega) b b2 b3 hb bW

/-- **W6 from `$8F06`** (`PrintStatusBarNumbers`: the low digit's selector `A + 1`, then the high one's), as a
clean-run piece. -/
theorem w6C_8F06 (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x400)
    (s lo hi8 : UInt8) (x : Ram)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8)
    (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) (hret : inW6 (retOf lo hi8) = false) :
    RunC (W6Pre 0x8F06 s lo hi8 lim1 lim2 x) [] (retOf lo hi8)
      (W6Post (retOf lo hi8) s lim1 lim2 x (fun b => b = stkW s ∨ b = stkW (s + -1) ∨ b = stkW (s + -2))) := by
  refine runC_of (D := inW6) (fun a ha => ⟨inW6_out a ha, fun e => by rw [e] at ha; simp [hret] at ha⟩) ?_
  intro δ _ t ⟨hat, hx, hcm, h1, h2⟩
  rw [← hx] at h1 h2 hcm
  have ho : (t.p.ram 0x300).toNat ≤ lim1 := hcm.1.2
  obtain ⟨N, a', x', y', p', R1, R', hi', hrun, hw1, hw2⟩ :=
    pbRun t.p.prg (WC_of_code hat.code) t.p.regs.a t.p.regs.x t.p.regs.y s t.p.regs.p t.p.ram hat.i (by omega)
      lo hi8 h1 h2 hr1 hr2
  obtain ⟨hm, hall⟩ := ms_run N (ms_of_at hat) hrun
  refine ⟨N, by unfold pcAt; rw [hm.regs]; rfl, hm.bad, hall, fun hcl => ?_⟩
  rw [hm.ram] at hcl
  have hc := clean_300 hcl
  have e0 : pbRam t.p.ram t.p.regs.a s 0x300 = t.p.ram 0x300 := pbRam_hi (by decide)
  have hcm0 : Committed lim1 lim2 (pbRam t.p.ram t.p.regs.a s) :=
    committed_keep (by omega) hl2 (fun b hb _ => pbRam_hi (UInt16.le_iff_toNat_le.mp hb)) hcm
  have hA := w6Out_300 hw1 (by rw [e0]; omega)
  rw [e0] at hA
  have hB := w6Out_300 hw2 (by omega)
  have hcm1 := committed_w6 hcm0 hl1 hl2 hw1 (by omega)
  refine ⟨at_of_ms hat hm hi', ?_, fun b hb b0 b2 b3 bW => ?_⟩
  · show Committed lim1 lim2 (Plan.Mach.run N t).p.ram
    rw [hm.ram]; exact committed_w6 hcm1 hl1 hl2 hw2 (by omega)
  show (Plan.Mach.run N t).p.ram b = x b
  simp only [not_or] at bW
  obtain ⟨w0, w1, w2⟩ := bW
  rw [hm.ram, ← hx, w6Out_frame hw2 (by omega) (by omega) b b2 b3 hb w0,
    w6Out_frame hw1 (by rw [e0]; omega) (by omega) b b2 b3 hb w2, pbRam_other b0 w0 w1]
  rfl

/-- The game timer's use: `RunGameTimer` jumps to `$8F06` with its own caller's return address `$AF37` on top
(entered from the `jsr` at `$AF35`), so the piece ends at `$AF38`, a boundary outside W6. -/
theorem w6_gameTimer_ret : retOf 0x37 0xAF = 0xAF38 ∧ inW6 0xAF38 = false ∧
    (32768 : UInt16) ≤ (0x37 : UInt8).toUInt16 ||| (0xAF : UInt8).toUInt16 <<< 8 ∧
    (0x37 : UInt8).toUInt16 ||| (0xAF : UInt8).toUInt16 <<< 8 ≤ (65519 : UInt16) := by decide

end Smb.Sim.Reader

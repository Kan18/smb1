import Smb.Data.ProofRom
import Smb.Routine.FlagPost

/-!
# `DigitsMathRoutine` (`$8F5F`–`$8F96`), the whole call, and the clock it leaves

Plain machine, as in `FlagPost`: the routine's bytes run from its entry with RAM, registers and the
rest of PRG arbitrary, to its `rts` (`$8F86`, not executed).

```
DigitsMathRoutine: lda OperMode; cmp #0; beq EraseDMods; ldx #5
AddModLoop:  lda DigitModifier,x; clc; adc DisplayDigits,y; bmi BorrowOne; cmp #10; bcs CarryOne
StoreNewD:   sta DisplayDigits,y; dey; dex; bpl AddModLoop
EraseDMods:  lda #0; ldx #6
EraseMLoop:  sta DigitModifier-1,x; dex; bpl EraseMLoop; rts
```

* `iter_reach`: one pass of the loop body, as `FlagPost.digitIter_reach`, with the frame facts a
  chain needs (`prg`, `S`, the I flag). Its RAM effect is `iterRam`.
* `loop_reach`: by induction, the passes for `x = k, …, 0` (`loopRam`).
* `erase_reach`: `EraseDMods` zeroes `$0133..$0139`.
* **`digitsMath_reach`**: the whole call. With `OperMode` 0 only the modifiers are cleared. Otherwise,
  with `Y = $23`, the clock `$07F8..$07FA` becomes `clockOut` of its digits and the modifiers
  `$0137..$0139`, and every byte outside `$0133..$0139` and `$07F5..$07FA` is kept.
* **`clock_tick`**: with the modifiers the two callers leave (`$0139 = $FF` from `AwardGameTimerPoints`
  `$D329` and `RunGameTimer` `$B78D`; `$0137 = $0138 = 0`, which every call's `EraseDMods` leaves), a
  nonzero clock of decimal digits ends one lower and still decimal. This is `FlagPost.tally_model`, now
  about the ROM's run (`clockOut 0 0 $FF = clockAfter`, `clockOut_eq_clockAfter`).
* `clock_rom`: the bytes are the ROM's.
-/

namespace Smb.Routine.FlagTally
open Smb Smb.Routine Smb.Routine.FlagPost Smb.Symbolic

set_option linter.unusedVariables false

/-! ## One pass -/

/-- `$8F5F`–`$8F67`: the `OperMode` test and `ldx #5`. -/
def prologueCode : List UInt8 := smbPrg% 0x8F5F 9

/-- The digit the pass for `y` writes, the modifier it reads, the one it carries into. -/
def digA (y : UInt8) : UInt16 := 0x7D7 + y.toUInt16 &&& 0x7FF
def modA (x : UInt8) : UInt16 := 0x134 + x.toUInt16 &&& 0x7FF
def carA (x : UInt8) : UInt16 := 0x133 + x.toUInt16 &&& 0x7FF

/-- One pass's RAM: the digit becomes `digitOut`, the previous modifier takes the carry. -/
def iterRam (x y : UInt8) (r : UInt16 → UInt8) : UInt16 → UInt8 := fun i =>
  if i = digA y then digitOut (r (modA x)) (r (digA y))
  else if i = carA x then r (carA x) + carryOut (r (modA x)) (r (digA y))
  else r i

def IterPost (x y sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧
  t.regs.x = x - 1 ∧ t.regs.y = y - 1 ∧
  t.regs.pc = (bif x == 0 then 0x8F7C else 0x8F68) ∧
  t.ram (digA y) = digitOut (ram (modA x)) (ram (digA y)) ∧
  t.ram (carA x) = ram (carA x) + carryOut (ram (modA x)) (ram (digA y)) ∧
  (∀ i : UInt16, i ≠ digA y → i ≠ carA x → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem iter_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x0F68 digitCode) (hI : (p &&& 4 == 0) = false)
    (hx : x ≤ 5) (hy : y ≤ 0x28) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0x8F68, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ IterPost x y sp ram prg t := by
  simp only [CodeAt, digitCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0x8F68, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 36719
  all_goals
    intros
    sym_run hrun [hcode, hI] until [36712, 36732]
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [IterPost, digA, modA, carA, digitOut, carryOut, ← and_assoc]
    refine ⟨?_, fun i h1 h2 => ?_⟩
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })

/-! ## Chaining reach theorems -/

attribute [local irreducible] CPU.runTo

/-- Two reach steps compose; the second may use what the first established. -/
theorem reach_trans {stop : UInt16} {K1 K2 : Nat} {s : Plain} {P Q : Plain → Prop}
    (h1 : ∀ m, ∃ j t, ((CPU.runTo (σ := Plain) stop (m + K1)).run s).2 = ((CPU.runTo stop (j + m)).run t).2 ∧ P t)
    (h2 : ∀ t, P t → ∀ m, ∃ j u, ((CPU.runTo (σ := Plain) stop (m + K2)).run t).2 =
      ((CPU.runTo stop (j + m)).run u).2 ∧ Q u) (m : Nat) :
    ∃ j u, ((CPU.runTo (σ := Plain) stop (m + (K1 + K2))).run s).2 = ((CPU.runTo stop (j + m)).run u).2 ∧ Q u := by
  obtain ⟨j1, t, e1, p1⟩ := h1 (m + K2)
  obtain ⟨j2, u, e2, q⟩ := h2 t p1 (j1 + m)
  refine ⟨j2 + j1, u, ?_, q⟩
  have hf : m + (K1 + K2) = m + K2 + K1 := by omega
  have hf2 : j1 + (m + K2) = j1 + m + K2 := by omega
  have hf3 : j2 + j1 + m = j2 + (j1 + m) := by omega
  rw [hf, e1, hf2, e2, hf3]

/-- Fuel can be raised: a reach theorem for `K` gives one for any `K' ≥ K`. -/
theorem reach_mono {stop : UInt16} {K K' : Nat} {s : Plain} {P : Plain → Prop} (hK : K ≤ K')
    (h : ∀ m, ∃ j t, ((CPU.runTo (σ := Plain) stop (m + K)).run s).2 = ((CPU.runTo stop (j + m)).run t).2 ∧ P t)
    (m : Nat) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + K')).run s).2 = ((CPU.runTo stop (j + m)).run t).2 ∧ P t := by
  obtain ⟨j, t, e, p⟩ := h (m + (K' - K))
  refine ⟨j + (K' - K), t, ?_, p⟩
  have hf : m + K' = m + (K' - K) + K := by omega
  have hf2 : j + (K' - K) + m = j + (m + (K' - K)) := by omega
  rw [hf, e, hf2]

/-- The state after a step, with what the chain carries: no `bad`, the code, `S` and the I flag. -/
def Frame (sp : UInt8) (prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false

/-- `iter_base` for any state at `$8F68`, with the RAM effect as `iterRam`. -/
theorem iter_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (sp : UInt8) (prg : UInt16 → UInt8) (hcode : CodeAt prg 0x0F68 digitCode)
    (t : Plain) (hf : Frame sp prg t) (hpc : t.regs.pc = 0x8F68)
    (hx : t.regs.x ≤ 5) (hy : t.regs.y ≤ 0x28) (m : Nat) :
    ∃ j u, ((CPU.runTo (σ := Plain) stop (m + 20)).run t).2 = ((CPU.runTo stop (j + m)).run u).2 ∧
      Frame sp prg u ∧ u.regs.x = t.regs.x - 1 ∧ u.regs.y = t.regs.y - 1 ∧
      u.regs.pc = (bif t.regs.x == 0 then 0x8F7C else 0x8F68) ∧
      u.ram = iterRam t.regs.x t.regs.y t.ram := by
  rcases t with ⟨⟨pc, a, x, y, sp', p⟩, ram, prg', cyc, bad⟩
  obtain ⟨hb, hpr, hs, hI⟩ := hf
  dsimp only at hb hpr hs hI hpc hx hy ⊢
  subst hb hpr hs hpc
  obtain ⟨j, u, e, hb, hpr, hs, hI', hux, huy, hupc, hd, hc, hfr⟩ :=
    iter_base stop hstop m a x y sp' p ram prg' cyc hcode hI hx hy
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hux, huy, hupc, ?_⟩
  funext i
  simp only [iterRam]
  by_cases h1 : i = digA y
  · subst h1; simp [hd]
  · by_cases h2 : i = carA x
    · subst h2; simp [h1, hc]
    · simp [h1, h2, hfr i h1 h2]

/-! ## The loop -/

/-- The passes for `x = k, …, 0`, `y` going down with `x`. -/
def loopRam : Nat → UInt8 → UInt16 → (UInt16 → UInt8) → UInt16 → UInt8
  | 0, y, _, r => iterRam 0 y r
  | k + 1, y, _, r => loopRam k (y - 1) 0 (iterRam (UInt8.ofNat (k + 1)) y r)

theorem loop_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (sp : UInt8) (prg : UInt16 → UInt8) (hcode : CodeAt prg 0x0F68 digitCode) (k : Nat) (hk : k ≤ 5) :
    ∀ (t : Plain), Frame sp prg t → t.regs.pc = 0x8F68 → t.regs.x = UInt8.ofNat k →
      k ≤ t.regs.y.toNat → t.regs.y ≤ 0x28 → ∀ m,
    ∃ j u, ((CPU.runTo (σ := Plain) stop (m + 20 * (k + 1))).run t).2 = ((CPU.runTo stop (j + m)).run u).2 ∧
      Frame sp prg u ∧ u.regs.pc = 0x8F7C ∧ u.ram = loopRam k t.regs.y 0 t.ram := by
  induction k with
  | zero =>
    intro t hf hpc hx hyk hy m
    obtain ⟨j, u, e, hf', -, -, hpc', hr⟩ := iter_reach stop hstop sp prg hcode t hf hpc (by rw [hx]; decide) hy m
    refine ⟨j, u, e, hf', ?_, ?_⟩
    · rw [hpc', hx]; rfl
    · rw [hr, hx]; rfl
  | succ k ih =>
    intro t hf hpc hx hyk hy m
    have hxle : t.regs.x ≤ 5 := by
      rw [hx]; exact UInt8.le_iff_toNat_le.mpr (by simp; omega)
    have h := reach_trans (stop := stop) (K1 := 20) (K2 := 20 * (k + 1)) (s := t)
      (P := fun u => Frame sp prg u ∧ u.regs.x = t.regs.x - 1 ∧ u.regs.y = t.regs.y - 1 ∧
        u.regs.pc = (bif t.regs.x == 0 then 0x8F7C else 0x8F68) ∧ u.ram = iterRam t.regs.x t.regs.y t.ram)
      (Q := fun u => Frame sp prg u ∧ u.regs.pc = 0x8F7C ∧ u.ram = loopRam (k + 1) t.regs.y 0 t.ram)
      (fun m => iter_reach stop hstop sp prg hcode t hf hpc hxle hy m)
      (by
        rintro u ⟨hf', hux, huy, hupc, hur⟩ m'
        have hx0 : (t.regs.x == 0) = false := by
          rw [hx]; simp only [beq_eq_false_iff_ne, ne_eq]
          intro h0; have := congrArg UInt8.toNat h0; simp [UInt8.toNat_ofNat] at this; omega
        rw [hx0] at hupc
        have hyn : (t.regs.y - 1).toNat = t.regs.y.toNat - 1 := by
          have := UInt8.toNat_lt t.regs.y
          simp only [UInt8.toNat_sub, UInt8.toNat_one, Nat.reducePow]; omega
        have hux' : u.regs.x = UInt8.ofNat k := by
          rw [hux, hx]; apply UInt8.toNat_inj.mp
          simp only [UInt8.toNat_sub, UInt8.toNat_ofNat', UInt8.toNat_one, Nat.reducePow]
          omega
        have huyk : k ≤ u.regs.y.toNat := by rw [huy, hyn]; omega
        have huy28 : u.regs.y ≤ 0x28 := by
          rw [huy]; apply UInt8.le_iff_toNat_le.mpr; rw [hyn]
          have := UInt8.le_iff_toNat_le.mp hy; simp only [UInt8.toNat_ofNat] at this ⊢; omega
        obtain ⟨j, w, e, hfw, hpcw, hrw⟩ := ih (by omega) u hf' (by simpa using hupc) hux' huyk huy28 m'
        refine ⟨j, w, e, hfw, hpcw, ?_⟩
        rw [hrw, huy, hur, hx]; rfl)
      m
    have hf2 : 20 + 20 * (k + 1) = 20 * (k + 1 + 1) := by omega
    rw [hf2] at h
    exact h

/-! ## `EraseDMods` -/

/-- `$8F7C`–`$8F86`. -/
def eraseCode : List UInt8 := smbPrg% 0x8F7C 11

def inMods (i : UInt16) : Bool := 0x133 ≤ i && i ≤ 0x139

def eraseRam (r : UInt16 → UInt8) : UInt16 → UInt8 := fun i => if inMods i then 0 else r i

def ErasePost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F86 ∧
  (∀ i : UInt16, t.ram i = bif inMods i then 0 else ram i)

set_option maxHeartbeats 40000000 in
theorem erase_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F7C ≤ a && a ≤ 0x8F86) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x0F7C eraseCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 25)).run ⟨⟨0x8F7C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ ErasePost sp ram prg t := by
  simp only [CodeAt, eraseCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 25)).run ⟨⟨0x8F7C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 36742
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [ErasePost, inMods, ← and_assoc]
    refine ⟨?_, fun i => ?_⟩
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })

theorem erase_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F7C ≤ a && a ≤ 0x8F86) = true → a ≠ stop)
    (sp : UInt8) (prg : UInt16 → UInt8) (hcode : CodeAt prg 0x0F7C eraseCode)
    (t : Plain) (hf : Frame sp prg t) (hpc : t.regs.pc = 0x8F7C) (m : Nat) :
    ∃ j u, ((CPU.runTo (σ := Plain) stop (m + 25)).run t).2 = ((CPU.runTo stop (j + m)).run u).2 ∧
      Frame sp prg u ∧ u.regs.pc = 0x8F86 ∧ u.ram = eraseRam t.ram := by
  rcases t with ⟨⟨pc, a, x, y, sp', p⟩, ram, prg', cyc, bad⟩
  obtain ⟨hb, hpr, hs, hI⟩ := hf
  dsimp only at hb hpr hs hI hpc ⊢
  subst hb hpr hs hpc
  obtain ⟨j, u, e, hb, hpr, hs, hI', hupc, hr⟩ := erase_base stop hstop m a x y sp' p ram prg' cyc hcode hI
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hupc, ?_⟩
  funext i
  rw [hr i]; simp only [eraseRam]; cases inMods i <;> rfl

/-! ## The prologue -/

def ProPost (y sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.y = y ∧
  (ram 0x770 = 0 → t.regs.pc = 0x8F7C) ∧ (ram 0x770 ≠ 0 → t.regs.pc = 0x8F68 ∧ t.regs.x = 5) ∧
  (∀ i : UInt16, t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem pro_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F68 || a == 0x8F7C) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x0F5F prologueCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0x8F5F, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ ProPost y sp ram prg t := by
  simp only [CodeAt, prologueCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0x8F5F, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [36712, 36732]
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [ProPost, ← and_assoc]
    refine ⟨?_, fun i => ?_⟩
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })
    · (try sym_exec [bne])

/-! ## The whole call -/

/-- The clock after a call with `Y = $23`, from its digits `d2 d1 d0` (`$07F8..$07FA`) and the
modifiers `m3 m4 m5` (`$0137..$0139`). -/
def clockOut (m3 m4 m5 d2 d1 d0 : UInt8) : UInt8 × UInt8 × UInt8 :=
  let c0 := carryOut m5 d0
  let c1 := carryOut (m4 + c0) d1
  (digitOut (m3 + c1) d2, digitOut (m4 + c0) d1, digitOut m5 d0)

theorem clockOut_eq_clockAfter (d2 d1 d0 : UInt8) : clockOut 0 0 0xFF d2 d1 d0 = clockAfter d2 d1 d0 := rfl

/-- The bytes a call with `Y = $23` writes: the modifiers and digits `$07F5..$07FA`. -/
def written (i : UInt16) : Bool := inMods i || (0x7F5 ≤ i && i ≤ 0x7FA)

def DigitsPost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0x8F86 ∧
  (∀ i, inMods i = true → t.ram i = 0) ∧
  (∀ i, written i = false → t.ram i = ram i) ∧
  (ram 0x770 = 0 → ∀ i, inMods i = false → t.ram i = ram i) ∧
  (ram 0x770 ≠ 0 → (t.ram 0x7F8, t.ram 0x7F9, t.ram 0x7FA) =
    clockOut (ram 0x137) (ram 0x138) (ram 0x139) (ram 0x7F8) (ram 0x7F9) (ram 0x7FA))

/-- The six passes with `Y = $23` on the clock's addresses. -/
theorem loopRam_clock (r : UInt16 → UInt8) :
    (loopRam 5 0x23 0 r 0x7F8, loopRam 5 0x23 0 r 0x7F9, loopRam 5 0x23 0 r 0x7FA) =
      clockOut (r 0x137) (r 0x138) (r 0x139) (r 0x7F8) (r 0x7F9) (r 0x7FA) := by
  simp (config := { decide := true }) [loopRam, iterRam, digA, modA, carA, clockOut]

theorem loopRam_frame (r : UInt16 → UInt8) (i : UInt16) (h : written i = false) :
    loopRam 5 0x23 0 r i = r i := by
  have n : ∀ c : UInt16, written c = true → i ≠ c := by
    intro c hc he; subst he; rw [h] at hc; exact Bool.false_ne_true hc
  have n1 := n 0x7F5 rfl; have n2 := n 0x7F6 rfl; have n3 := n 0x7F7 rfl
  have n4 := n 0x7F8 rfl; have n5 := n 0x7F9 rfl; have n6 := n 0x7FA rfl
  have n7 := n 0x133 rfl; have n8 := n 0x134 rfl; have n9 := n 0x135 rfl
  have n10 := n 0x136 rfl; have n11 := n 0x137 rfl; have n12 := n 0x138 rfl
  simp (config := { decide := true }) [loopRam, iterRam, digA, carA, n1, n2, n3, n4, n5, n6,
    n7, n8, n9, n10, n11, n12]

set_option maxHeartbeats 4000000 in
theorem digitsMath_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (m : Nat) (a x sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hpro : CodeAt prg 0x0F5F prologueCode) (hdig : CodeAt prg 0x0F68 digitCode)
    (hera : CodeAt prg 0x0F7C eraseCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 149)).run ⟨⟨0x8F5F, a, x, 0x23, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ DigitsPost sp ram prg t := by
  have hs1 : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F68 || a == 0x8F7C) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  have hs2 : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  have hs3 : ∀ a : UInt16, (0x8F7C ≤ a && a ≤ 0x8F86) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  by_cases hop : ram 0x770 = 0
  · -- Title screen: straight to `EraseDMods`.
    exact reach_mono (by omega) (fun m => reach_trans (stop := stop) (K1 := 4) (K2 := 25)
      (s := ⟨⟨0x8F5F, a, x, 0x23, sp, p⟩, ram, prg, cyc, false⟩)
      (P := ProPost 0x23 sp ram prg) (Q := DigitsPost sp ram prg)
      (fun m => pro_base stop hs1 m a x 0x23 sp p ram prg cyc hpro hI)
      (by
        rintro t ⟨hb, hpr, hs, hI', hy, hz, -, hr⟩ m'
        obtain ⟨j, u, e, hf, hpc, hur⟩ := erase_reach stop hs3 sp prg hera t ⟨hb, hpr, hs, hI'⟩ (hz hop) m'
        refine ⟨j, u, e, hf, hpc, ?_, ?_, ?_, ?_⟩
        · intro i hi; rw [hur]; simp [eraseRam, hi]
        · intro i hi; simp only [written, Bool.or_eq_false_iff] at hi
          rw [hur]; simp [eraseRam, hi.1, hr]
        · intro _ i hi; rw [hur]; simp [eraseRam, hi, hr]
        · intro h; exact absurd hop h) m) m
  · -- The six passes, then `EraseDMods`.
    have hloop : ∀ t, ProPost 0x23 sp ram prg t → ∀ m', ∃ j u,
        ((CPU.runTo (σ := Plain) stop (m' + (120 + 25))).run t).2 = ((CPU.runTo stop (j + m')).run u).2 ∧
          DigitsPost sp ram prg u := by
      rintro t ⟨hb, hpr, hs, hI', hy, -, hnz, hr⟩ m'
      obtain ⟨hpc, hx⟩ := hnz hop
      have htr : t.ram = ram := funext hr
      exact reach_trans (stop := stop) (K1 := 120) (K2 := 25) (s := t)
        (P := fun u => Frame sp prg u ∧ u.regs.pc = 0x8F7C ∧ u.ram = loopRam 5 0x23 0 ram)
        (Q := DigitsPost sp ram prg)
        (fun m => by
          obtain ⟨j, u, e, hf, hpc', hur⟩ := loop_reach stop hs2 sp prg hdig 5 (Nat.le_refl _) t
            ⟨hb, hpr, hs, hI'⟩ hpc (by rw [hx]; rfl) (by rw [hy]; decide) (by rw [hy]; decide) m
          exact ⟨j, u, e, hf, hpc', by rw [hur, hy, htr]⟩)
        (by
          rintro u ⟨hf, hpc', hur⟩ m''
          obtain ⟨j, w, e, hfw, hpcw, hwr⟩ := erase_reach stop hs3 sp prg hera u hf hpc' m''
          refine ⟨j, w, e, hfw, hpcw, ?_, ?_, ?_, ?_⟩
          · intro i hi; rw [hwr]; simp [eraseRam, hi]
          · intro i hi
            have hi' := hi; simp only [written, Bool.or_eq_false_iff] at hi'
            rw [hwr]; simp only [eraseRam, hi'.1]; rw [hur]; exact loopRam_frame ram i hi
          · intro h; exact absurd h hop
          · intro _
            have h7 : ∀ i : UInt16, (i = 0x7F8 ∨ i = 0x7F9 ∨ i = 0x7FA) → w.ram i = loopRam 5 0x23 0 ram i := by
              intro i hi; rw [hwr, eraseRam, hur]; rcases hi with h | h | h <;> subst h <;> rfl
            rw [h7 _ (by simp), h7 _ (by simp), h7 _ (by simp)]
            exact loopRam_clock ram)
        m'
    exact reach_mono (by omega) (fun m => reach_trans (stop := stop) (K1 := 4) (K2 := 120 + 25)
      (s := ⟨⟨0x8F5F, a, x, 0x23, sp, p⟩, ram, prg, cyc, false⟩)
      (P := ProPost 0x23 sp ram prg) (Q := DigitsPost sp ram prg)
      (fun m => pro_base stop hs1 m a x 0x23 sp p ram prg cyc hpro hI) hloop m) m

/-! ## The clock goes down by one -/

def decimal (d : UInt8) : Prop := d ≤ 9

def clockNat (d2 d1 d0 : UInt8) : Nat := 100 * d2.toNat + 10 * d1.toNat + d0.toNat

set_option maxRecDepth 100000 in
theorem tally_decimal : ∀ a b c : Fin 10,
    let o := clockAfter (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c)
    o.1 ≤ 9 ∧ o.2.1 ≤ 9 ∧ o.2.2 ≤ 9 := by
  decide

theorem fin_of_decimal {d : UInt8} (h : d ≤ 9) : ∃ a : Fin 10, d = UInt8.ofNat a.val := by
  have h' := UInt8.le_iff_toNat_le.mp h
  refine ⟨⟨d.toNat, by simp at h'; omega⟩, ?_⟩
  simp

/-- A call with the callers' modifiers takes a nonzero decimal clock down by exactly one, and leaves
it decimal. -/
theorem clock_tick (d2 d1 d0 : UInt8) (h2 : decimal d2) (h1 : decimal d1) (h0 : decimal d0)
    (hnz : clockNat d2 d1 d0 ≠ 0) :
    let o := clockOut 0 0 0xFF d2 d1 d0
    clockNat o.1 o.2.1 o.2.2 + 1 = clockNat d2 d1 d0 ∧ decimal o.1 ∧ decimal o.2.1 ∧ decimal o.2.2 := by
  obtain ⟨a, rfl⟩ := fin_of_decimal h2
  obtain ⟨b, rfl⟩ := fin_of_decimal h1
  obtain ⟨c, rfl⟩ := fin_of_decimal h0
  rw [clockOut_eq_clockAfter]
  have hm := tally_model a b c (by
    intro he; simp only [Prod.mk.injEq] at he; apply hnz
    simp [clockNat, UInt8.toNat_ofNat, he.1, he.2.1, he.2.2])
  have hd := tally_decimal a b c
  refine ⟨?_, hd⟩
  have ha : (UInt8.ofNat a.val).toNat = a.val := by simp; omega
  have hb : (UInt8.ofNat b.val).toNat = b.val := by simp; omega
  have hc : (UInt8.ofNat c.val).toNat = c.val := by simp; omega
  simp only [clockNat, ha, hb, hc]
  simpa [clockVal] using hm

/-- The ROM's call, from either caller (`Y = $23`, `$0139 = $FF`), with the modifiers `$0137`,
`$0138` clear as the previous call's `EraseDMods` left them, outside the title screen: the clock goes
down by one and stays decimal, the modifiers are cleared, and nothing outside `$0133..$0139` and
`$07F5..$07FA` changes. -/
theorem digitsMath_tick (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (m : Nat) (a x sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hpro : CodeAt prg 0x0F5F prologueCode) (hdig : CodeAt prg 0x0F68 digitCode)
    (hera : CodeAt prg 0x0F7C eraseCode) (hI : (p &&& 4 == 0) = false)
    (hop : ram 0x770 ≠ 0) (h5 : ram 0x139 = 0xFF) (h4 : ram 0x138 = 0) (h3 : ram 0x137 = 0)
    (hd2 : decimal (ram 0x7F8)) (hd1 : decimal (ram 0x7F9)) (hd0 : decimal (ram 0x7FA))
    (hnz : clockNat (ram 0x7F8) (ram 0x7F9) (ram 0x7FA) ≠ 0) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 149)).run ⟨⟨0x8F5F, a, x, 0x23, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ Frame sp prg t ∧ t.regs.pc = 0x8F86 ∧
      clockNat (t.ram 0x7F8) (t.ram 0x7F9) (t.ram 0x7FA) + 1 = clockNat (ram 0x7F8) (ram 0x7F9) (ram 0x7FA) ∧
      decimal (t.ram 0x7F8) ∧ decimal (t.ram 0x7F9) ∧ decimal (t.ram 0x7FA) ∧
      (∀ i, inMods i = true → t.ram i = 0) ∧ (∀ i, written i = false → t.ram i = ram i) := by
  obtain ⟨j, t, e, hf, hpc, hz, hfr, -, hc⟩ :=
    digitsMath_reach stop hstop m a x sp p ram prg cyc hpro hdig hera hI
  refine ⟨j, t, e, hf, hpc, ?_⟩
  have hc' := hc hop
  rw [h3, h4, h5] at hc'
  have ht := clock_tick _ _ _ hd2 hd1 hd0 hnz
  rw [← hc'] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hz, hfr⟩

/-! ## The ROM -/

def rom (addr : UInt16) : UInt8 := Smb.prg.get! (addr &&& 0x7FFF).toNat

theorem prologue_rom : CodeAt rom 0x0F5F prologueCode := codeAt_of_matches _ _ _ (by native_decide)
theorem digit_rom : CodeAt rom 0x0F68 digitCode := codeAt_of_matches _ _ _ (by native_decide)
theorem erase_rom : CodeAt rom 0x0F7C eraseCode := codeAt_of_matches _ _ _ (by native_decide)

#print axioms digitsMath_reach
#print axioms digitsMath_tick
#print axioms digit_rom

end Smb.Routine.FlagTally

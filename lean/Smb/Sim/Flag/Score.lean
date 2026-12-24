import Smb.Sim.Flag.ScoreRun
import Smb.Sim.Flag.Seg

/-!
# The flag's score path as a clean staged segment (`$AF32` → `$AF35`)

* `scorePiece` (`$AF32` → `$B8AC`, `RunC`): `fScore` on `nrun`, lifted by `ms_run`. The run's two W6 records
  (`pbRun`: coins, then the score) and the leading-zero blank `$BC43` (`w6Out_blank`: the blank goes to the
  score record's first digit, so the record stays a record) keep `Committed lim1 lim2`, with the room from the clean
  run at `$B8AC` (`$300 ≤ $34 ≤ lim1`).
* Then `FPGfx` by `segF` (`Run.toC`).
* **`flag_score_stage`**: `StSegC Inv r $AF32 $F9 (flagApply r) $AF35 $F9` for `flagHere r`, sliding and done, and
  `flagOk r` (`$753` = 0, `$10F` ≤ 4), given `Committed lim1 lim2` from `Inv`, `$6EA` ∈ {`$28`,`$70`,`$A8`} from
  `Inv`, and `FlagScoreKeeps Inv lim1 lim2`.

S on the path: `$F9` at the call, `$F7` in `FlagpoleRoutine`, `$F5` in `AddToScore`, `$F3` in `DigitsMathRoutine` and
at `PrintStatusBarNumbers`' entry, `$F1` and below inside W6 (`pbRun`): every push is at `$1E0`-`$1F9`, above the
digit modifiers `$133`-`$139` the routine writes (`$134 + X`, X = 3 or 4: `$137`/`$138`).
-/
namespace Smb.Sim.Flag
open Smb Smb.Abs Smb.Mach Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Reader Smb.Model.Play Smb.Committed
open Smb.Hardware Smb.Sim.Bgc

/-- The cells below `$800` the run may change besides the modelled ones: `FgOut` and buffer 1's record area. -/
def FsOut (i : UInt16) : Bool := FgOut i || (0x300 ≤ i && i ≤ 0x33F)

/-- The modelled cells the score path writes (one player): `$08`, `$0E`, the digit modifiers, the digits. -/
def fsW (i : UInt16) : Bool := i == 0x08 || i == 0x0E || (0x133 ≤ i && i ≤ 0x139) || (0x7DD ≤ i && i ≤ 0x7E2)

/-- **What keeping the invariant over the score path needs**: from the entry RAM `x`, the RAM `z` at `$B8AC`
(buffers committed, unchanged outside `FsOut` and `fsW`, modifiers `$137`/`$138` zero, `$0E` = 5, `$08` = 5) and the
RAM `y` at `$AF35` (unchanged from `z` outside `FgOut`). -/
def FlagScoreKeeps (Inv : Model.Play.Ram → Prop) (lim1 lim2 : Nat) : Prop :=
  ∀ x z y, Inv x → flagHere x = true → (flagSliding x && flagDone x) = true → flagOk x = true →
    Committed lim1 lim2 z → (∀ i, i < 0x800 → FsOut i = false → fsW i = false → z i = x i) →
    z 0x137 = 0 → z 0x138 = 0 → z 0x0E = 5 → z 0x08 = 5 →
    (∀ i, i < 0x800 → FgOut i = false → y i = z i) → Inv y

/-! ## The model on the score path -/

theorem dmPass_other (q : Model.Play.Ram) (x y : UInt8) (i : UInt16) (h1 : i ≠ 0x7D7 + y.toUInt16) (h2 : i ≠ 0x133 + x.toUInt16) :
    dmPass q x y i = q i := by
  simp [dmPass, h1, h2]

theorem digitsMath_other (q : Model.Play.Ram) (i : UInt16) (h1 : i < 0x133 ∨ 0x139 < i) (h2 : i < 0x7DD ∨ 0x7E2 < i) :
    digitsMath q 0x0B i = q i := by
  have n : ∀ c : UInt16, (0x133 ≤ c ∧ c ≤ 0x139) ∨ (0x7DD ≤ c ∧ c ≤ 0x7E2) → i ≠ c := by
    intro c hc e; subst e
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;>
      first | exact absurd (UInt16.lt_of_lt_of_le h1 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h1) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_lt_of_le h2 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h2) (UInt16.lt_irrefl _)
  have hr : ¬ (0x133 ≤ i ∧ i ≤ 0x139) := by
    rintro ⟨a, b⟩
    rcases h1 with h | h
    · exact absurd (UInt16.lt_of_lt_of_le h a) (UInt16.lt_irrefl _)
    · exact absurd (UInt16.lt_of_le_of_lt b h) (UInt16.lt_irrefl _)
  unfold digitsMath
  simp only [hr, ite_false]
  split
  · rfl
  · simp (disch := exact n _ (by decide)) only [dmPass_other]

theorem cart_mod {v : UInt8} (h : v ≤ 4) :
    (0x134 : UInt16) + (cart (0xB850 + v.toUInt16)).toUInt16 = 0x137 ∨
      (0x134 : UInt16) + (cart (0xB850 + v.toUInt16)).toUInt16 = 0x138 := by
  have t := flag_tables.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at t
  rcases v_cases h with rfl | rfl | rfl | rfl | rfl
  · left; rw [t.1]; decide
  · left; rw [t.2.1]; decide
  · right; rw [t.2.2.1]; decide
  · right; rw [t.2.2.2.1]; decide
  · right; rw [t.2.2.2.2.1]; decide

theorem fsW_false {i : UInt16} (h : fsW i = false) :
    i ≠ 0x08 ∧ i ≠ 0x0E ∧ (i < 0x133 ∨ 0x139 < i) ∧ (i < 0x7DD ∨ 0x7E2 < i) := by
  revert h; simp only [fsW]; bv_decide

/-- **On the score path `flagApply` changes only `fsW`**, `$0E` := 5. -/
theorem flagApply_score (r : Model.Play.Ram) (hsd : (flagSliding r && flagDone r) = true) (hok : flagOk r = true) :
    flagApply r 0x0E = 5 ∧ ∀ i, fsW i = false → flagApply r i = r i := by
  simp only [Bool.and_eq_true] at hsd
  have h753 : r 0x753 = 0 := by simp only [flagOk, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
  have h10F : r 0x10F ≤ 4 := by
    simp only [flagOk, hsd.1, hsd.2, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    exact hok.2
  have e : flagApply r = flagScore (setR r 0x08 5) := by
    unfold flagApply; simp only [hsd.1, hsd.2, if_true]
  rw [e]
  have q10F : setR r 0x08 5 0x10F = r 0x10F := by simp [setR]
  have q753 : setR r 0x08 5 0x753 = 0 := by simp [setR, h753]
  have cy : cart (0xBBFA + (0 : UInt8).toUInt16) = 0x0B := by
    rw [show ((0 : UInt8).toUInt16) = 0 by rfl, show (0xBBFA : UInt16) + 0 = 0xBBFA by rfl]; exact flag_tables.1
  refine ⟨by simp [flagScore, setR], fun i hi => ?_⟩
  obtain ⟨n8, nE, n1, n2⟩ := fsW_false hi
  unfold flagScore
  simp only [q10F, q753, cy]
  simp only [setR, if_neg nE]
  rw [digitsMath_other _ _ n1 n2]
  have nm : i ≠ 0x134 + (cart (0xB850 + (r 0x10F).toUInt16)).toUInt16 := by
    rcases cart_mod h10F with h | h <;> rw [h] <;> rintro rfl <;> revert n1 <;> decide
  simp only [setR, nm, n8, ite_false]

/-! ## The blank keeps the score record a record -/

theorem w6Out_blank {s : UInt8} {R R' : Model.Play.Ram} (hw : W6Out 1 s R R') (ho : (R 0x300).toNat ≤ 0xE0) :
    W6Out 1 s R (blankR R') := by
  unfold blankR; split
  · rename_i hz
    unfold W6Out at hw ⊢
    rw [if_pos (by decide)] at hw ⊢
    obtain ⟨e300, eH, eL, eT, hfr⟩ := hw
    have hL : w6Len 1 = 6 := by decide
    rw [hL] at e300 eL eT hfr ⊢
    have ho' : R 0x300 ≤ 0xE0 := UInt8.le_iff_toNat_le.mpr (by simpa using ho)
    have ea : (0x2FB : UInt16) + (R' 0x300).toUInt16 = 0x304 + (R 0x300).toUInt16 := by
      rw [e300]; revert ho'; bv_decide
    rw [ea]
    have d300 : (0x300 : UInt16) ≠ 0x304 + (R 0x300).toUInt16 := by revert ho'; bv_decide
    have dH : (0x301 : UInt16) + (R 0x300).toUInt16 ≠ 0x304 + (R 0x300).toUInt16 := by revert ho'; bv_decide
    have dL : (0x303 : UInt16) + (R 0x300).toUInt16 ≠ 0x304 + (R 0x300).toUInt16 := by revert ho'; bv_decide
    have dT : (0x304 : UInt16) + (R 0x300 + 6).toUInt16 ≠ 0x304 + (R 0x300).toUInt16 := by revert ho'; bv_decide
    refine ⟨by rw [upd_other _ _ _ _ d300]; exact e300, by rw [upd_other _ _ _ _ dH]; exact eH,
      by rw [upd_other _ _ _ _ dL]; exact eL, by rw [upd_other _ _ _ _ dT]; exact eT, fun b b2 b3 b0 bW hb => ?_⟩
    have db : b ≠ 0x304 + (R 0x300).toUInt16 := by
      intro e; subst e
      have : ((0x304 : UInt16) + (R 0x300).toUInt16).toNat = 0x304 + (R 0x300).toNat := by
        simp [UInt16.toNat_add]; omega
      rw [this] at hb; simp at hb; omega
    rw [upd_other _ _ _ _ db]; exact hfr b b2 b3 b0 bW hb
  · exact hw


theorem w6Out1_300 {s : UInt8} {R R' : Model.Play.Ram} (hw : W6Out 1 s R R') (ho : (R 0x300).toNat ≤ 0xE0) :
    (R' 0x300).toNat = (R 0x300).toNat + 9 := by
  unfold W6Out at hw; rw [if_pos (by decide)] at hw
  rw [hw.1, show w6Len 1 = 6 by decide]; simp [UInt8.toNat_add]; omega

/-! ## From the entry to `$B8AC` -/

theorem fsOut_facts {i : UInt16} (ho : FsOut i = false) (hw : fsW i = false) :
    i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 0x1F1 ∧ i ≠ 0x1F2 ∧ i ≠ 0x1F3 ∧ i ≠ 0x1F4 ∧ i ≠ 0x1F5 ∧ i ≠ 0x0E ∧
    (i < 0x2FB ∨ 0x33F < i) ∧ (i < 0x133 ∨ 0x139 < i) ∧ (i < 0x7DD ∨ 0x7E2 < i) ∧
    (i < 0x1F4 ∨ 0x1F9 < i) := by
  revert ho hw; simp only [FsOut, FgOut, fsW]; bv_decide

theorem fsR5_frame (R : Model.Play.Ram) (v : UInt8) (i : UInt16) (hw : fsW i = false) (hs : i < 0x1F4 ∨ 0x1F9 < i) :
    fsR5 R v i = R i := by
  have n : ∀ c : UInt16, 0x1F4 ≤ c → c ≤ 0x1F9 → i ≠ c := by
    intro c a b e; subst e
    rcases hs with h | h
    · exact absurd (UInt16.lt_of_lt_of_le h a) (UInt16.lt_irrefl _)
    · exact absurd (UInt16.lt_of_le_of_lt b h) (UInt16.lt_irrefl _)
  obtain ⟨n8, -, n1, -⟩ := fsW_false hw
  have nx : i ≠ 0x134 + (gX v).toUInt16 := by
    rcases gX_cases v with e | e <;> rw [e] <;> rintro rfl <;> revert n1 <;> decide
  simp only [fsR5, upd, nx, n8, ite_false]
  simp only [n 0x1F4 (by decide) (by decide), n 0x1F5 (by decide) (by decide), n 0x1F6 (by decide) (by decide),
    n 0x1F7 (by decide) (by decide), n 0x1F8 (by decide) (by decide), n 0x1F9 (by decide) (by decide), ite_false]

theorem fsR8_frame (R : Model.Play.Ram) (v : UInt8) (i : UInt16) (hw : fsW i = false) (hs : i < 0x1F4 ∨ 0x1F9 < i) :
    fsR8 R v i = R i := by
  obtain ⟨-, -, n1, n2⟩ := fsW_false hw
  have a4 : i ≠ 0x1F4 := by rintro rfl; rcases hs with h | h <;> revert h <;> decide
  have a5 : i ≠ 0x1F5 := by rintro rfl; rcases hs with h | h <;> revert h <;> decide
  simp only [fsR8, upd, a4, a5, ite_false]
  rw [eraseR_other _ _ n1, fsDM_cells _ _ n1 n2, fsR5_frame R v i hw hs]

/-- The final RAM below `$2FB` (but the scratch/stack cells W6 writes, and `$0E`) is `fsR8`'s. -/
theorem fs_chain {R R1 R9 : Model.Play.Ram} {v : UInt8}
    (hw1 : W6Out 3 (0xF3 + -2) (pbRam (fsR8 R v) 2 0xF3) R1) (hw2 : W6Out 1 0xF3 R1 R9)
    (h0 : (fsR8 R v 0x300).toNat ≤ 0x3E) (hb : (R9 0x300).toNat ≤ 0x34) (i : UInt16)
    (hr : i.toNat < 0x2FB ∨ 0x33F < i.toNat) (b0 : i ≠ 0) (b2 : i ≠ 2) (b3 : i ≠ 3) (w1 : i ≠ 0x1F1)
    (w2 : i ≠ 0x1F2) (w3 : i ≠ 0x1F3) (nE : i ≠ 0x0E) :
    upd (blankR R9) 0x0E 5 i = fsR8 R v i := by
  have e0 : pbRam (fsR8 R v) 2 0xF3 0x300 = fsR8 R v 0x300 := pbRam_hi (by decide)
  have hA := w6Out_300 hw1 (by rw [e0]; omega)
  rw [e0] at hA
  have hB := w6Out_300 hw2 (by omega)
  have hr' : i.toNat < 0x300 ∨ 0x33F < i.toNat := by omega
  have hbl : blankR R9 i = R9 i := by
    unfold blankR; split
    · have : i ≠ 0x2FB + (R9 0x300).toUInt16 := by
        intro e; subst e
        have : ((0x2FB : UInt16) + (R9 0x300).toUInt16).toNat = 0x2FB + (R9 0x300).toNat := by
          simp [UInt16.toNat_add]; omega
        rw [this] at hr; omega
      rw [upd_other _ _ _ _ this]
    · rfl
  rw [upd_other _ _ _ _ nE, hbl,
    w6Out_frame hw2 (by omega) (by omega) i b2 b3 hr' (by rw [show stkW 0xF3 = 0x1F3 by decide]; exact w3),
    w6Out_frame hw1 (by rw [e0]; omega) (by omega) i b2 b3 hr' (by rw [show stkW (0xF3 + -2) = 0x1F1 by decide]; exact w1),
    pbRam_other b0 (by rw [show stkW 0xF3 = 0x1F3 by decide]; exact w3)
      (by rw [show stkW (0xF3 + -1) = 0x1F2 by decide]; exact w2)]

theorem fs_committed {lim1 lim2 : Nat} (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x400) {R R1 R9 : Model.Play.Ram}
    {v : UInt8} (hc : Committed lim1 lim2 R)
    (hw1 : W6Out 3 (0xF3 + -2) (pbRam (fsR8 R v) 2 0xF3) R1) (hw2 : W6Out 1 0xF3 R1 R9)
    (h0 : fsR8 R v 0x300 = R 0x300) (hb : (R9 0x300).toNat ≤ lim1) :
    Committed lim1 lim2 (upd (blankR R9) 0x0E 5) := by
  have c8 : Committed lim1 lim2 (fsR8 R v) := committed_keep (by omega) hl2 (fun a h1 h2 => fsR8_frame R v a
    (by revert h1 h2; simp only [fsW]; bv_decide) (Or.inr (by revert h1; bv_decide))) hc
  have cp : Committed lim1 lim2 (pbRam (fsR8 R v) 2 0xF3) :=
    committed_keep (by omega) hl2 (fun b hb _ => pbRam_hi (UInt16.le_iff_toNat_le.mp hb)) c8
  have e0 : pbRam (fsR8 R v) 2 0xF3 0x300 = fsR8 R v 0x300 := pbRam_hi (by decide)
  have ho : (R 0x300).toNat ≤ lim1 := hc.1.2
  have hA := w6Out_300 hw1 (by rw [e0, h0]; omega)
  rw [e0, h0] at hA
  have hB := w6Out_300 hw2 (by omega)
  have c1 := committed_w6 cp hl1 hl2 hw1 (by omega)
  have hbl300 : blankR R9 0x300 = R9 0x300 := by
    unfold blankR; split
    · have h9 := w6Out1_300 hw2 (by omega)
      have : (0x300 : UInt16) ≠ 0x2FB + (R9 0x300).toUInt16 := by
        intro e
        have : ((0x2FB : UInt16) + (R9 0x300).toUInt16).toNat = 0x2FB + (R9 0x300).toNat := by
          simp [UInt16.toNat_add]; omega
        rw [← e] at this; simp at this; omega
      rw [upd_other _ _ _ _ this]
    · rfl
  have c9 := committed_w6 c1 hl1 hl2 (w6Out_blank hw2 (by omega)) (by rw [hbl300]; exact hb)
  exact committed_keep (by omega) hl2 (fun a h1 _ => upd_other _ _ _ _ (by intro e; subst e; revert h1; decide)) c9

theorem inFSA_dom (a : UInt16) (h : inFSA a = true) : dV [0xAF32] a = true ∧ a ≠ 0xB8AC := by
  have hall : bndList.all (fun b => !(inFSA b) || b == 0xAF32) = true := by decide
  constructor
  · cases hb : Bnd a
    · simp [dV, hb]
    · simp only [Bnd, List.contains_iff_mem] at hb
      have := List.all_eq_true.mp hall a hb
      simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      subst this; decide
  · intro e; subst e; revert h; decide

/-- The entry RAM's facts the pieces carry. -/
def ScK (Inv : Model.Play.Ram → Prop) (r x : Model.Play.Ram) : Prop :=
  Inv x ∧ AgreeM x r ∧ FrameOk 0xF9 x ∧ flagHere x = true ∧ (flagSliding x && flagDone x) = true ∧ flagOk x = true

/-- The RAM at `$B8AC`. -/
def ScoreMidR (lim1 lim2 : Nat) (x z : Model.Play.Ram) : Prop :=
  Committed lim1 lim2 z ∧ (∀ i, i < 0x800 → FsOut i = false → fsW i = false → z i = x i) ∧
    z 0x137 = 0 ∧ z 0x138 = 0 ∧ z 0x0E = 5 ∧ z 0x08 = 5

def ScoreMid (lim1 lim2 : Nat) (x : Model.Play.Ram) (c : Plan.Core) : Prop := FPre c ∧ ScoreMidR lim1 lim2 x c.p.ram

theorem flagOk_congr {x r : Model.Play.Ram} (h : AgreeM x r) : flagOk x = flagOk r := by
  simp only [flagOk, flagSliding, flagHere, flagDone, h 0x1B (by decide), h 0x0E (by decide), h 0x1D (by decide),
    h 0xD4 (by decide), h 0xCE (by decide), h 0x753 (by decide), h 0x10F (by decide)]

/-- **`$AF32` → `$B8AC` on the score path**, clean run. -/
theorem scorePiece {Inv : Model.Play.Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x400) (hP : ∀ x, Inv x → Committed lim1 lim2 x)
    (h6 : ∀ x, Inv x → x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8) {r : Model.Play.Ram}
    (hfl : flagHere r = true) (hsd : (flagSliding r && flagDone r) = true) (hok : flagOk r = true) :
    RunC (Stage Inv r 0xAF32 0xF9) [0xAF32] 0xB8AC (fun c => ∃ x, ScK Inv r x ∧ ScoreMid lim1 lim2 x c) := by
  intro δ _ t hp k hk hcl
  have hat := hp.here
  have ag : AgreeM t.p.ram r := hp.agree
  have hfx : flagHere t.p.ram = true := by rw [flagHere_congr ag]; exact hfl
  have hsx : (flagSliding t.p.ram && flagDone t.p.ram) = true := by rw [flagSD_congr ag]; exact hsd
  have hox : flagOk t.p.ram = true := by rw [flagOk_congr ag]; exact hok
  have h1 : t.p.ram 0x1B = 0x30 := by simpa [flagHere] using hfx
  have hsx' := hsx
  simp only [flagSliding, flagHere, flagDone, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at hsx'
  obtain ⟨⟨⟨-, h2⟩, h3⟩, hdd⟩ := hsx'
  have hd : 0xAA ≤ t.p.ram 0xD4 ∨ (t.p.ram 0xD4 < 0xAA ∧ 0xA2 ≤ t.p.ram 0xCE) := by
    rcases hdd with e | e
    · exact Or.inl e
    · by_cases e' : 0xAA ≤ t.p.ram 0xD4
      · exact Or.inl e'
      · exact Or.inr ⟨UInt8.not_le.mp e', e⟩
  have h753 : t.p.ram 0x753 = 0 := by simp only [flagOk, Bool.and_eq_true, beq_iff_eq] at hox; exact hox.1
  have h10F : t.p.ram 0x10F ≤ 4 := by
    simp only [flagOk, hsx, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hox
    exact hox.2
  have hcx := hP _ hp.inv
  have ho : (t.p.ram 0x300).toNat ≤ lim1 := hcx.1.2
  obtain ⟨N, p', R1, R9, f', hrun, hw1, hw2⟩ := fScore t.p.prg (FS_of_code hat.code) (TC_of_code hat.code)
    (WC_of_code hat.code) t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram hat.i h1 h2 h3 hd h753 h10F
    (by omega)
  obtain ⟨hm, hall⟩ := ms_run N (ms_of_at hat) hrun
  have hN : pcAt t N = 0xB8AC := by unfold pcAt; rw [hm.regs]
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc hN)
  refine ⟨?_, fun j hj => (hall j (by omega)).1, fun j hj => ?_, fun hpc => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hm.bad
  · rcases Nat.lt_or_eq_of_le (Nat.le_trans hj hkN) with h | h
    · exact Or.inl (inFSA_dom _ (hall j h).2.1).1
    · right; rw [h]; exact hN
  · have : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd hpc (inFSA_dom _ (hall k h).2.1).2
      · exact h
    subst this
    have hc9 := hcl k (Nat.le_refl _)
    rw [hm.ram] at hc9
    have v8 := fsR8_vals t.p.ram (t.p.ram 0x10F)
    have hb9 : (R9 0x300).toNat ≤ 0x34 := by
      have := clean_300 hc9
      have e : upd (blankR R9) 0x0E 5 0x300 = blankR R9 0x300 := upd_other _ _ _ _ (by decide)
      rw [e] at this
      unfold blankR at this; split at this
      · have h9 := w6Out1_300 hw2 (by
          have e0 : pbRam (fsR8 t.p.ram (t.p.ram 0x10F)) 2 0xF3 0x300 = fsR8 t.p.ram (t.p.ram 0x10F) 0x300 :=
            pbRam_hi (by decide)
          have hA := w6Out_300 hw1 (by rw [e0, v8.2.2.2.2.2.2.2]; omega)
          rw [e0, v8.2.2.2.2.2.2.2] at hA
          omega)
        have ne : (0x300 : UInt16) ≠ 0x2FB + (R9 0x300).toUInt16 := by
          intro e
          have hy := UInt8.toNat_lt (R9 0x300)
          have : ((0x2FB : UInt16) + (R9 0x300).toUInt16).toNat = 0x2FB + (R9 0x300).toNat := by
            simp [UInt16.toNat_add]; omega
          rw [← e] at this; simp at this; omega
        rwa [upd_other _ _ _ _ ne] at this
      · exact this
    have ch := fs_chain hw1 hw2 (by rw [v8.2.2.2.2.2.2.2]; omega) hb9
    have chR : ∀ i : UInt16, i < 0x800 → FsOut i = false → fsW i = false →
        upd (blankR R9) 0x0E 5 i = t.p.ram i := by
      intro i _ ho' hw'
      obtain ⟨b0, b2, b3, w1, w2, w3, w4, w5, nE, hr, -, -, hs⟩ := fsOut_facts ho' hw'
      rw [ch i (by rcases hr with h | h
                   · left; exact UInt16.lt_iff_toNat_lt.mp h
                   · right; exact UInt16.lt_iff_toNat_lt.mp h) b0 b2 b3 w1 w2 w3 nE,
        fsR8_frame _ _ i hw' hs]
    have ch' : ∀ i : UInt16, (i < 0x2FB) → i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 0x1F1 → i ≠ 0x1F2 → i ≠ 0x1F3 →
        i ≠ 0x0E → upd (blankR R9) 0x0E 5 i = fsR8 t.p.ram (t.p.ram 0x10F) i := fun i h a b c d e f g =>
      ch i (Or.inl (UInt16.lt_iff_toNat_lt.mp h)) a b c d e f g
    refine ⟨t.p.ram, ⟨hp.inv, ag, hp.frm, hfx, hsx, hox⟩, ⟨⟨at_of_ms hat hm f', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_⟩⟩
    · show (Plan.Mach.run k t).p.regs.x = 5; rw [hm.regs]
    · show (Plan.Mach.run k t).p.ram 0x08 = 5
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact v8.2.2.2.2.2.2.1
    · show (Plan.Mach.run k t).p.ram 0x1F8 = 0x34
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact v8.2.2.2.2.1
    · show (Plan.Mach.run k t).p.ram 0x1F9 = 0xAF
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact v8.2.2.2.2.2.1
    · show (Plan.Mach.run k t).p.ram 0x6EA = 0x28 ∨ (Plan.Mach.run k t).p.ram 0x6EA = 0x70 ∨
        (Plan.Mach.run k t).p.ram 0x6EA = 0xA8
      rw [hm.ram, chR _ (by decide) (by decide) (by decide)]; exact h6 _ hp.inv
    · show Committed lim1 lim2 (Plan.Mach.run k t).p.ram
      rw [hm.ram]; exact fs_committed hl1 hl2 hcx hw1 hw2 v8.2.2.2.2.2.2.2 (by omega)
    · intro i hi ho' hw'; show (Plan.Mach.run k t).p.ram i = t.p.ram i; rw [hm.ram]; exact chR i hi ho' hw'
    · show (Plan.Mach.run k t).p.ram 0x137 = 0
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [fsR8, upd]; simp [eraseR, upd]
    · show (Plan.Mach.run k t).p.ram 0x138 = 0
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [fsR8, upd]; simp [eraseR, upd]
    · show (Plan.Mach.run k t).p.ram 0x0E = 5; rw [hm.ram]; simp [upd]
    · show (Plan.Mach.run k t).p.ram 0x08 = 5
      rw [hm.ram, ch' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact v8.2.2.2.2.2.2.1


/-! ## `FPGfx`, and the staged segment -/

theorem dV_tail {a : UInt16} (h : (!(TF.at a).isEmpty) = true) : dV [0xAF35] a = true := by
  have e : bndLit = bndList := rfl
  have := okF_of_dom h
  simp only [okF, e, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
  simp only [dV, Bnd, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The tail from `$B8AC`, carrying the RAM there. -/
theorem tailPiece (lim1 lim2 : Nat) (x : Model.Play.Ram) :
    Run (ScoreMid lim1 lim2 x) [0xAF35] 0xAF35 (fun c' => ∃ z, ScoreMidR lim1 lim2 x z ∧ At 0xAF35 0xF9 c' ∧
      ∀ i, i < 0x800 → FgOut i = false → c'.p.ram i = z i) := by
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := segF δ t hp.1 k hk
  exact ⟨b, fun j hj => ⟨(g j hj).1, dV_tail (g j hj).2⟩, fun e => ⟨t.p.ram, hp.2, (q e).1, (q e).2⟩⟩

theorem mcell_fs {i : UInt16} (h : Mcell i = true) (hE : i ≠ 0x0E) : FsOut i = false ∧ fsW i = false := by
  revert h hE; simp only [Mcell, FsOut, FgOut, fsW]; bv_decide

/-- **The flag's score path, staged**, for every device, on clean runs. -/
theorem flag_score_stage {Inv : Model.Play.Ram → Prop} (lim1 lim2 : Nat) (hl0 : 0x34 ≤ lim1) (hl1 : lim1 ≤ 0x3E)
    (hl2 : lim2 ≤ 0x400) (hP : ∀ x, Inv x → Committed lim1 lim2 x)
    (h6 : ∀ x, Inv x → x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8) (hK : FlagScoreKeeps Inv lim1 lim2)
    {r : Model.Play.Ram} (hfl : flagHere r = true) (hsd : (flagSliding r && flagDone r) = true)
    (hok : flagOk r = true) :
    StSegC Inv r 0xAF32 0xF9 (flagApply r) 0xAF35 0xF9 := by
  have p1 := scorePiece (Inv := Inv) lim1 lim2 hl0 hl1 hl2 hP h6 hfl hsd hok
  have p2 : ∀ x, RunC (fun c => ScK Inv r x ∧ ScoreMid lim1 lim2 x c) [0xAF35] 0xAF35
      (fun c => ScK Inv r x ∧ ∃ z, ScoreMidR lim1 lim2 x z ∧ At 0xAF35 0xF9 c ∧
        ∀ i, i < 0x800 → FgOut i = false → c.p.ram i = z i) :=
    fun x => RunC.andK fun _ => Run.toC (tailPiece lim1 lim2 x)
  have p := Reader.RunC.domV (W := [0xAF32, 0xAF35]) (Smb.Sim.RunC.then p1 (Reader.RunC.exR p2)) (by decide)
  have fa := flagApply_score r hsd hok
  refine Smb.Sim.RunC.post p fun c ⟨x, ⟨hI, hag, hfr, hfx, hsx, hox⟩, z, ⟨hcz, hzx, h7, h8, hE, h08⟩, hat, hcz'⟩ => ?_
  refine ⟨hat, fun i hi => ?_, hK x z c.p.ram hI hfx hsx hox hcz hzx h7 h8 hE h08 hcz', fun e he => ?_⟩
  · show c.p.ram i = flagApply r i
    rw [hcz' i (Mcell_lt hi) (mcell_fgout hi)]
    by_cases e : i = 0x0E
    · subst e; rw [hE, fa.1]
    · obtain ⟨h1, h2⟩ := mcell_fs hi e
      rw [hzx i (Mcell_lt hi) h1 h2, fa.2 i h2]; exact hag i hi
  · have ef : frameS 0xF9 = [(0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    have he' := he
    rw [ef] at he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    show c.p.ram e.1 = e.2
    rcases he' with rfl | rfl <;>
    · rw [hcz' _ (by decide) (by decide), hzx _ (by decide) (by decide) (by decide)]; exact hfr _ he

end Smb.Sim.Flag

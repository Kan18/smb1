import Smb.Sim.Timer.Run
import Smb.Model.Play.GameTimer

/-!
# `DigitsMathRoutine` for the game timer (`Y = $23`): the six passes, the erase loop, `rts`, and `$B795 → $8F06`

Every pass is one of `tItP`/`tItB`/`tItC` (Run.lean); `tIt` states them at once with `dmDig`.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Sim.Reader
open Smb.Model.Play (dmDig)

/-- One pass on RAM: modifier at `ma`, digit at `da`, next modifier at `ca`. -/
def passA (R : Ram) (ma da ca : UInt16) : Ram :=
  upd (upd R ca (R ca + (dmDig (R ma) (R da)).2)) da (dmDig (R ma) (R da)).1

theorem upd_self0 (R : Ram) (a : UInt16) : upd R a (R a + 0) = R := by
  funext i; simp only [upd]; split <;> simp_all

/-- **One pass**, whichever case. -/
theorem tIt (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : X ≤ 5)
    (hy : Y ≤ 0x24) (pc : UInt16) (hpc : pc = if X = 0 then 0x8F7C else 0x8F68) (X' Y' : UInt8)
    (hX : X' = X + 255) (hY : Y' = Y + 255) (ma da ca : UInt16) (hma : ma = 0x134 + X.toUInt16)
    (hda : da = 0x7D7 + Y.toUInt16) (hca : ca = 0x133 + X.toUInt16) :
    ∃ n, ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM n ⟨0x8F68, a, X, Y, s, p⟩ R = some (⟨pc, a', X', Y', s, p'⟩, passA R ma da ca) := by
  subst hX hY hma hda hca
  unfold passA dmDig
  by_cases hn : (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)) &&& 128 = 0
  · by_cases hl : 10 ≤ R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)
    · rw [if_neg (by simpa using hn), if_pos hl]
      obtain ⟨a', p', h4, e⟩ := tItC prg hc a X Y s p R hi hx hy hn hl pc hpc
      exact ⟨14, a', p', h4, e⟩
    · rw [if_neg (by simpa using hn), if_neg hl]
      simp only [upd_self0]
      obtain ⟨a', p', h4, e⟩ := tItP prg hc a X Y s p R hi hx hy hn (by simpa using hl) pc hpc
      exact ⟨10, a', p', h4, e⟩
  · rw [if_pos hn]
    obtain ⟨a', p', h4, e⟩ := tItB prg hc a X Y s p R hi hx hy hn pc hpc
    exact ⟨11, a', p', h4, e⟩

/-- The six passes for the game timer: digits `$7FA` … `$7F5`, modifiers `$139` … `$134`. -/
def tLoopR (R : Ram) : Ram :=
  passA (passA (passA (passA (passA (passA R 0x139 0x7FA 0x138) 0x138 0x7F9 0x137) 0x137 0x7F8 0x136)
    0x136 0x7F7 0x135) 0x135 0x7F6 0x134) 0x134 0x7F5 0x133

theorem tLoop (prg : Ram) (hc : TC prg) (a s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ n, ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT n ⟨0x8F68, a, 5, 0x23, s, p⟩ R = some (⟨0x8F7C, a', 0xFF, 0x1D, s, p'⟩, tLoopR R) := by
  obtain ⟨n1, a1, p1, f1, e1⟩ := tIt prg hc a 5 0x23 s p R hi (by decide) (by decide) 0x8F68 (by decide)
    4 0x22 (by decide) (by decide) 0x139 0x7FA 0x138 (by decide) (by decide) (by decide)
  obtain ⟨n2, a2, p2, f2, e2⟩ := tIt prg hc a1 4 0x22 s p1 _ f1 (by decide) (by decide) 0x8F68 (by decide)
    3 0x21 (by decide) (by decide) 0x138 0x7F9 0x137 (by decide) (by decide) (by decide)
  obtain ⟨n3, a3, p3, f3, e3⟩ := tIt prg hc a2 3 0x21 s p2 _ f2 (by decide) (by decide) 0x8F68 (by decide)
    2 0x20 (by decide) (by decide) 0x137 0x7F8 0x136 (by decide) (by decide) (by decide)
  obtain ⟨n4, a4, p4, f4, e4⟩ := tIt prg hc a3 2 0x20 s p3 _ f3 (by decide) (by decide) 0x8F68 (by decide)
    1 0x1F (by decide) (by decide) 0x136 0x7F7 0x135 (by decide) (by decide) (by decide)
  obtain ⟨n5, a5, p5, f5, e5⟩ := tIt prg hc a4 1 0x1F s p4 _ f4 (by decide) (by decide) 0x8F68 (by decide)
    0 0x1E (by decide) (by decide) 0x135 0x7F6 0x134 (by decide) (by decide) (by decide)
  obtain ⟨n6, a6, p6, f6, e6⟩ := tIt prg hc a5 0 0x1E s p5 _ f5 (by decide) (by decide) 0x8F7C (by decide)
    0xFF 0x1D (by decide) (by decide) 0x134 0x7F5 0x133 (by decide) (by decide) (by decide)
  exact ⟨_, a6, p6, f6, nrun_mono inDM_GT _ _ _ _
    (nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans e4 (nrun_trans e5 e6)))))⟩

/-- The erase loop's result: `$133`–`$139` := 0. -/
def eraseR (R : Ram) : Ram :=
  upd (upd (upd (upd (upd (upd (upd R 0x139 0) 0x138 0) 0x137 0) 0x136 0) 0x135 0) 0x134 0) 0x133 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
/-- `EraseDMods` (`$8F7C`), `rts` to `$B795` (return bytes `$94`/`$B7` at `$1F6`/`$1F7`), `lda #$A4`,
`jmp $8F06`. -/
theorem tEnd (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h6 : R 0x1F6 = 0x94) (h7 : R 0x1F7 = 0xB7) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 26 ⟨0x8F7C, a, X, Y, 0xF5, p⟩ R = some (⟨0x8F06, 0xA4, 0xFF, Y, 0xF7, p'⟩, eraseR R) := by
  tc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [g8F7C, g8F7D]
    nx [g8F7E, g8F7F]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F86, h6, h7]
    nx [gB795, gB796]
    nx [gB797, gB798, gB799]
    rfl
  case f => simp [nz_4, hi, alu_4]

theorem passA_other (R : Ram) (ma da ca i : UInt16) (h1 : i ≠ da) (h2 : i ≠ ca) : passA R ma da ca i = R i := by
  simp [passA, upd, h1, h2]
theorem passA_da (R : Ram) (ma da ca : UInt16) : passA R ma da ca da = (dmDig (R ma) (R da)).1 := by
  simp [passA, upd]
theorem passA_ca (R : Ram) (ma da ca : UInt16) (h : ca ≠ da) :
    passA R ma da ca ca = R ca + (dmDig (R ma) (R da)).2 := by
  simp [passA, upd, h]

/-- The six passes write only `$133`–`$139` and `$7F5`–`$7FA`. -/
theorem tLoopR_other (R : Ram) (i : UInt16) (h1 : i < 0x133 ∨ 0x139 < i) (h2 : i < 0x7F5 ∨ 0x7FA < i) :
    tLoopR R i = R i := by
  have n : ∀ c : UInt16, (0x133 ≤ c ∧ c ≤ 0x139) ∨ (0x7F5 ≤ c ∧ c ≤ 0x7FA) → i ≠ c := by
    intro c hc e; subst e
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;>
      first | exact absurd (UInt16.lt_of_lt_of_le h1 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h1) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_lt_of_le h2 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h2) (UInt16.lt_irrefl _)
  unfold tLoopR
  rw [passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)),
    passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)),
    passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide))]

/-- From `$B786` (after the hurry-up test) to `$8F06`: `$787 := $18`, `$139 := $FF`, `jsr $8F5F`, the loop,
the erase, `rts`, `lda #$A4`, `jmp $8F06`. -/
theorem tRest (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h0 : R 0x770 ≠ 0) :
    ∃ n, ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT n ⟨0xB786, a, X, Y, 0xF7, p⟩ R =
        some (⟨0x8F06, 0xA4, 0xFF, 0x1D, 0xF7, p'⟩,
          eraseR (tLoopR (upd (upd (upd (upd R 0x787 0x18) 0x139 0xFF) 0x1F7 0xB7) 0x1F6 0x94))) := by
  obtain ⟨p1, f1, e1⟩ := tSet prg hc a X Y 0xF7 p R hi
  have e2 := tJsr2 prg hc 0xFF X 0x23 p1 (upd (upd R 0x787 0x18) 0x139 0xFF) f1
  obtain ⟨a3, p3, f3, e3⟩ := tDM0 prg hc 0xFF X 0x23 0xF5 p1
    (upd (upd (upd (upd R 0x787 0x18) 0x139 0xFF) 0x1F7 0xB7) 0x1F6 0x94) f1
    (by simp only [upd]; simpa using h0)
  replace e3 := nrun_mono inDM_GT _ _ _ _ e3
  obtain ⟨n4, a4, p4, f4, e4⟩ := tLoop prg hc a3 0xF5 p3
    (upd (upd (upd (upd R 0x787 0x18) 0x139 0xFF) 0x1F7 0xB7) 0x1F6 0x94) f3
  obtain ⟨p5, f5, e5⟩ := tEnd prg hc a4 0xFF 0x1D p4
    (tLoopR (upd (upd (upd (upd R 0x787 0x18) 0x139 0xFF) 0x1F7 0xB7) 0x1F6 0x94)) f4
    (by rw [tLoopR_other _ _ (by decide) (by decide)]; simp [upd])
    (by rw [tLoopR_other _ _ (by decide) (by decide)]; simp [upd])
  exact ⟨_, p5, f5, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans e4 e5)))⟩

/-- The hurry-up write: `$FC := $40` when the clock reads 1 0 0. -/
def hurryR (R : Ram) : Ram :=
  if R 0x7F8 = 1 ∧ (R 0x7F9 ||| R 0x7FA) = 0 then upd R 0xFC 0x40 else R

/-- The RAM after the tick path, `$AF35` to `$8F06`. -/
def tickR (R : Ram) : Ram :=
  eraseR (tLoopR (upd (upd (upd (upd (hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37)) 0x787 0x18) 0x139 0xFF)
    0x1F7 0xB7) 0x1F6 0x94))

/-- **The tick path on `nrun`**, `jsr $B74F` at `$AF35` (S = `$F9`) to `$8F06` (S = `$F7`, `A = $A4`). -/
theorem tTick (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h0 : R 0x770 ≠ 0) (h1 : 8 ≤ R 0x0E) (h2 : R 0x0E ≠ 0x0B) (h3 : R 0xB5 < 2) (h4 : R 0x787 = 0)
    (hz : R 0x7F8 ||| R 0x7F9 ||| R 0x7FA ≠ 0) :
    ∃ n, ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT n ⟨0xAF35, a, X, Y, 0xF9, p⟩ R = some (⟨0x8F06, 0xA4, 0xFF, 0x1D, 0xF7, p'⟩, tickR R) := by
  have e1 := tJsr prg hc a X Y p R hi
  have k : ∀ i : UInt16, i ≠ 0x1F8 → i ≠ 0x1F9 → upd (upd R 0x1F9 0xAF) 0x1F8 0x37 i = R i := by
    intro i a b; simp [upd, a, b]
  obtain ⟨a2, p2, f2, e2⟩ := tGate prg hc a X Y 0xF7 p (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) hi (by rw [k _ (by decide) (by decide)]; exact h0)
    (by rw [k _ (by decide) (by decide)]; exact h1) (by rw [k _ (by decide) (by decide)]; exact h2)
    (by rw [k _ (by decide) (by decide)]; exact h3) (by rw [k _ (by decide) (by decide)]; exact h4)
  obtain ⟨a3, p3, f3, e3⟩ := tNZ prg hc a2 X Y 0xF7 p2 (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) f2
    (by rw [k _ (by decide) (by decide), k _ (by decide) (by decide), k _ (by decide) (by decide)]; exact hz)
  have h0' : hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) 0x770 ≠ 0 := by
    unfold hurryR; split
    · simp only [upd]; simpa using h0
    · rw [k _ (by decide) (by decide)]; exact h0
  have fin : ∀ n4 a4 y4 p4, p4 &&& 4 ≠ 0 →
      nrun prg inGT n4 ⟨0xB774, a3, X, Y, 0xF7, p3⟩ (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) =
        some (⟨0xB786, a4, X, y4, 0xF7, p4⟩, hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37)) →
      ∃ n, ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
        nrun prg inGT n ⟨0xAF35, a, X, Y, 0xF9, p⟩ R = some (⟨0x8F06, 0xA4, 0xFF, 0x1D, 0xF7, p'⟩, tickR R) := by
    intro n4 a4 y4 p4 f4 e4
    obtain ⟨n5, p5, f5, e5⟩ := tRest prg hc a4 X y4 p4 _ f4 h0'
    exact ⟨_, p5, f5, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans e4 e5)))⟩
  by_cases g1 : upd (upd R 0x1F9 0xAF) 0x1F8 0x37 0x7F8 = 1
  · by_cases g2 : (upd (upd R 0x1F9 0xAF) 0x1F8 0x37 0x7F9 ||| upd (upd R 0x1F9 0xAF) 0x1F8 0x37 0x7FA) = 0
    · obtain ⟨y4, p4, f4, e4⟩ := tH3 prg hc a3 X Y 0xF7 p3 _ f3 g1 g2
      have : hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) = upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) 0xFC 0x40 := by
        simp only [hurryR]; rw [if_pos ⟨g1, g2⟩]
      exact fin _ _ _ _ f4 (by rw [this]; exact e4)
    · obtain ⟨a4, y4, p4, f4, e4⟩ := tH2 prg hc a3 X Y 0xF7 p3 _ f3 g1 g2
      have : hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) = upd (upd R 0x1F9 0xAF) 0x1F8 0x37 := by
        simp only [hurryR]; rw [if_neg (fun h => g2 h.2)]
      exact fin _ _ _ _ f4 (by rw [this]; exact e4)
  · obtain ⟨y4, p4, f4, e4⟩ := tH1 prg hc a3 X Y 0xF7 p3 _ f3 g1
    have : hurryR (upd (upd R 0x1F9 0xAF) 0x1F8 0x37) = upd (upd R 0x1F9 0xAF) 0x1F8 0x37 := by
      simp only [hurryR]; rw [if_neg (fun h => g1 h.1)]
    exact fin _ _ _ _ f4 (by rw [this]; exact e4)

end Smb.Sim.Reader

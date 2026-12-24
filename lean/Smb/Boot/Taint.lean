import Smb.Routine.TaintNesFrame
import Smb.Goal.OneOne

/-!
# Startup frames 7 → 32 for every input

`BootPrefix` shows the first seven frames ignore the controller. From frame 8 the game reads the pad every
frame, into `SavedJoypad1Bits` (`$06FC`) and `JoypadBitMask` (`$074A`), and nothing else depends on it
before the title menu's first read at the end of frame 32. Here the tainted machine (`TaintNesFrame`)
runs frames 8..32 from `boot 7` for all input bytes at once (`bootLs`, checked by `native_decide`), and
`boot_agree` says the state after any input list of length 8..32 agrees with one of that frame's states:
equal to it outside the tainted RAM cells and the pad fields.

Corollaries, for every input list of at most 32 frames: the run stays in the model, `OperMode` (`$0770`)
is 0 (so not `left`, and no control start), and after exactly 32 frames `IntervalTimerControl`
(`$077F`) is 16.
-/
namespace Smb.Boot.Taint
open Smb Smb.Goal Smb.Routine.TaintNes Smb.Routine.BootPrefix

/-- The frames from `L`, `n` times: the list of each frame's states. -/
def reachAll : Nat → List TN → Option (List (List TN))
  | 0, L => some [L]
  | n + 1, L => match absFrame L with
    | none => none
    | some L' => (reachAll n L').map (L :: ·)

theorem reachAll_spec : ∀ (n : Nat) (L : List TN) (Ls : List (List TN)), reachAll n L = some Ls →
    Ls.length = n + 1 ∧ Ls[0]? = some L ∧ ∀ j, j < n → ∃ A B, Ls[j]? = some A ∧ Ls[j + 1]? = some B ∧ absFrame A = some B := by
  intro n
  induction n with
  | zero => intro L Ls h; simp only [reachAll, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro L Ls h
    simp only [reachAll] at h
    split at h
    · cases h
    · rename_i L' hL'
      cases hr : reachAll n L' with
      | none => rw [hr] at h; cases h
      | some Rs =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, h0, hstep⟩ := ih L' Rs hr
        refine ⟨by simp [hlen], rfl, fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨L, L', rfl, by simpa using h0, hL'⟩
        | succ j =>
          obtain ⟨A, B, hA, hB, hAB⟩ := hstep j (by omega)
          exact ⟨A, B, by simpa using hA, by simpa using hB, hAB⟩

/-- A clean cell with a given value. -/
def cellIs (t : TN) (a : Nat) (v : UInt8) : Bool := t.taint.get! a == 0 && t.n.ram.get! a == v

/-- What every state of frame `7 + j` has. -/
def goodT (j : Nat) (t : TN) : Bool :=
  !t.n.unmodelled && cellIs t 0x770 0 && (j != 25 || cellIs t 0x77F 16)

def checkLs (Ls : List (List TN)) : Bool := (List.range 26).all (fun j => (Ls.getD j []).all (goodT j))

def bootCheck : Bool := (reachAll 25 [TN.ofNES (boot 7)]).any checkLs

theorem boot_check : bootCheck = true := by native_decide

theorem any_some {R : Option (List (List TN))} (h : R.any checkLs = true) : ∃ Ls, R = some Ls ∧ checkLs Ls = true := by
  cases R with
  | none => cases h
  | some Ls => exact ⟨Ls, rfl, h⟩

/-- The states of frame `7 + j`. -/
def bootLs : List (List TN) := (reachAll 25 [TN.ofNES (boot 7)]).getD []

theorem bootLs_spec : reachAll 25 [TN.ofNES (boot 7)] = some bootLs ∧
    ∀ j, j < 26 → ∀ t ∈ bootLs.getD j [], goodT j t = true := by
  obtain ⟨Ls, hR, hc⟩ := any_some (R := reachAll 25 [TN.ofNES (boot 7)]) boot_check
  have hb : bootLs = Ls := by unfold bootLs; rw [hR]; rfl
  rw [hb]
  refine ⟨hR, fun j hj t ht => ?_⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hc j (List.mem_range.mpr hj)) t ht

theorem boot_ram_size : (boot 7).ram.size = 0x800 := by native_decide

theorem runFrames_append (l r : List UInt8) (s : NES) :
    NES.runFrames (l ++ r) s = NES.runFrames r (NES.runFrames l s) := by
  simp only [NES.runFrames, List.foldl_append]

theorem getD_of_get? {Ls : List (List TN)} {j : Nat} {A : List TN} (h : Ls[j]? = some A) : Ls.getD j [] = A := by
  simp [List.getD_eq_getElem?_getD, h]

theorem bootLs_step (j : Nat) (hj : j < 25) : absFrame (bootLs.getD j []) = some (bootLs.getD (j + 1) []) := by
  obtain ⟨_, _, hstep⟩ := reachAll_spec 25 _ _ bootLs_spec.1
  obtain ⟨A, B, hA, hB, hAB⟩ := hstep j hj
  rw [getD_of_get? hA, getD_of_get? hB]; exact hAB

theorem bootLs_zero : bootLs.getD 0 [] = [TN.ofNES (boot 7)] := by
  obtain ⟨_, h0, _⟩ := reachAll_spec 25 _ _ bootLs_spec.1
  exact getD_of_get? h0

/-- **Frames 8..32 agree with the tainted run**: after 7 frames and `r` more (1 to 25), the state agrees with
one of `bootLs`'s states for that frame. -/
theorem boot_agree (l : List UInt8) (hl : l.length = 7) : ∀ (n : Nat) (r : List UInt8), r.length = n → 1 ≤ n → n ≤ 25 →
    ∃ t ∈ bootLs.getD n [], Agree t (NES.runFrames (l ++ r) initial) := by
  intro n
  induction n with
  | zero => intro _ _ h; exact absurd h (by omega)
  | succ n ih =>
    intro r hr _ hn
    rcases List.eq_nil_or_concat r with h | ⟨r', b, rfl⟩
    · subst h; simp at hr
    have hr' : r'.length = n := by simp at hr; omega
    rw [List.concat_eq_append, ← List.append_assoc, runFrames_append]
    show ∃ t ∈ bootLs.getD (n + 1) [], Agree t (NES.frame b 0 (NES.runFrames (l ++ r') initial))
    by_cases h0 : n = 0
    · subst h0
      rw [List.length_eq_zero_iff.mp hr', List.append_nil]
      have hc := boot_prefix l (by omega)
      rw [hl] at hc
      rw [FrameReuse.canonical_frame_congr _ _ hc b 0]
      have h1 := bootLs_step 0 (by omega)
      rw [bootLs_zero] at h1
      exact absFrame_sound h1 b ⟨_, List.mem_singleton_self _, agree_ofNES _ boot_ram_size⟩
    · obtain ⟨t, ht, hat⟩ := ih r' hr' (by omega) (by omega)
      exact absFrame_sound (bootLs_step n (by omega)) b ⟨t, ht, hat⟩

/-! ## What the states share -/

theorem agree_unmodelled {t : TN} {c : NES} (h : Agree t c) : c.unmodelled = t.n.unmodelled := by
  rw [← h.gr]

theorem agree_cell {t : TN} {c : NES} (h : Agree t c) {a : Nat} {v : UInt8} (ha : a < 0x800)
    (hc : cellIs t a v = true) : byte c a = v := by
  simp only [cellIs, Bool.and_eq_true, beq_iff_eq] at hc
  show c.ram.get! a = v
  rw [h.ram a ha hc.1, hc.2]

theorem boot_early : (List.range 8).all (fun k => !(boot k).unmodelled && byte (boot k) 0x770 == 0) = true := by
  native_decide

/-- **For every input list of at most 32 frames**: still in the model, and `OperMode` is 0. After exactly 32
frames, `IntervalTimerControl` is 16. -/
theorem startup32 (l : List UInt8) (hl : l.length ≤ 32) :
    (NES.runFrames l initial).unmodelled = false ∧ byte (NES.runFrames l initial) 0x770 = 0 ∧
      (l.length = 32 → byte (NES.runFrames l initial) 0x77F = 16) := by
  by_cases h7 : l.length ≤ 7
  · have hb := List.all_eq_true.mp boot_early l.length (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
    · rw [boot_unmodelled l h7]; exact hb.1
    · show (NES.runFrames l initial).ram.get! 0x770 = 0
      rw [boot_ram l h7]; exact hb.2
  · have hsplit : l = l.take 7 ++ l.drop 7 := (List.take_append_drop 7 l).symm
    have hl7 : (l.take 7).length = 7 := by simp; omega
    have hd : (l.drop 7).length = l.length - 7 := by simp
    obtain ⟨t, ht, hat⟩ := boot_agree (l.take 7) hl7 (l.length - 7) (l.drop 7) hd (by omega) (by omega)
    rw [← hsplit] at hat
    have hg := bootLs_spec.2 (l.length - 7) (by omega) t ht
    simp only [goodT, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hg
    obtain ⟨⟨hu, h770⟩, h77f⟩ := hg
    refine ⟨by rw [agree_unmodelled hat]; exact hu, agree_cell hat (by decide) h770, fun h => ?_⟩
    rcases h77f with h' | h'
    · exact absurd (by omega) h'
    · exact agree_cell hat (by decide) h'

theorem take_length_le (inputs : List UInt8) (k : Nat) : (inputs.take k).length ≤ k := by simp; omega

/-- Up to frame 32, OperMode 0: not `left`, no control start, in the model. -/
theorem upTo32 (inputs : List UInt8) (k : Nat) (hk : k ≤ 32) :
    left (at' inputs k) = false ∧ inGame (at' inputs k) = false ∧ (at' inputs k).unmodelled = false := by
  obtain ⟨hu, h0, _⟩ := startup32 (inputs.take k) (Nat.le_trans (take_length_le inputs k) hk)
  have hg : inGame (at' inputs k) = false := by
    show (byte (NES.runFrames (inputs.take k) initial) 0x770 == 1) = false
    rw [h0]; rfl
  refine ⟨?_, hg, hu⟩
  unfold left; rw [hg]; rfl

/-- The title menu's first frame: after 32 frames of any input, `IntervalTimerControl` is 16. -/
theorem itc32 (inputs : List UInt8) (h : 32 ≤ inputs.length) : byte (at' inputs 32) 0x77F = 16 :=
  (startup32 (inputs.take 32) (take_length_le inputs 32)).2.2 (by simp; omega)

end Smb.Boot.Taint

import Smb.Level.Play.Floor
import Smb.Level.Play.Opening

/-!
# Where Mario can be when he goes down the bonus pipe

`HandlePipeEntry` starts the entry at `$DEFA` only with the right foot on `$11` and the left on `$10`, the top of the
enterable pipe. The foot probes are 3 and 12 pixels right of his position, and the block buffer has 32 columns, so with
these tiles only in buffer columns 25 and 26 his position is 404 to 412 modulo 512: the low byte `$86` is 148 to 156 and
the page `$6D` is odd. That the check finds only such boxes at `$DEFA` is the data's part: the dead cut `pipeDead`.

The other part (`pipe_need`): once the screen is 525 pixels in, he is at 524 or more (he is on the screen,
`Steer.shown`), so below 916 he is not on an odd page at 148 to 156.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Stride
open Smb.Bound.SpeedLink (HC hc pos16)

theorem pos16_eq (a b : UInt8) : pos16 a b = a.toUInt16 * 256 + b.toUInt16 := by
  simp only [pos16]; bv_decide

theorem pos16_toNat (a b : UInt8) : (pos16 a b).toNat = 256 * a.toNat + b.toNat := by
  rw [pos16_eq]
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]
  omega

/-- The screen's position as `HC.L`. -/
theorem screen_L (r : Ram) : Scroll.screen r = (hc r).L.toNat := by
  simp only [Scroll.screen, hc, HC.L, pos16_toNat]

/-- The pipe's dead cut: `$DEFA` with the page in `pages` and the low byte in `xs`. -/
def pipeDead (pages xs : List UInt8) : Dead := (0xDEFA, [(0x6D, .set pages), (0x86, .set xs)])

theorem window_core (pg px lp lx : UInt8) (sh : (pos16 pg px - pos16 lp lx) + 1 ≤ 0xF1) (hL : 525 ≤ pos16 lp lx)
    (hP : pos16 pg px = 65535 ∨ pos16 pg px < 916) (hx : 148 ≤ px ∧ px ≤ 156) (hpg : pg &&& 1 = 1) : False := by
  simp only [pos16] at *
  bv_decide

/-- **On the screen, with the screen 525 pixels in and him short of 916, he is not over the pipe.** -/
theorem pipe_need {pages xs : List UInt8} (hp : pages.all (· &&& 1 == 1) = true) (hx : xs.all (fun v => 148 ≤ v && v ≤ 156) = true)
    {y : Ram} (s : Steer y) (hL : 525 ≤ Scroll.screen y) (hP : place y = 65535 ∨ place y < 916) :
    ¬ (pipeDead pages xs).Holds y := by
  intro h
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [VS.mem, List.contains_iff_mem] at h1 h2
  have e1 := List.all_eq_true.1 hp _ h1
  have e2 := List.all_eq_true.1 hx _ h2
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at e1 e2
  refine window_core (y 0x6D) (y 0x86) (y 0x71A) (y 0x71C) ?_ ?_ ?_ e2 e1
  · have := s.shown
    simpa [shown, hc, HC.D, HC.P, HC.L, decide_eq_true_eq] using of_decide_eq_true this
  · rw [screen_L] at hL
    exact UInt16.le_iff_toNat_le.2 (by simpa [hc, HC.L] using hL)
  · unfold place at hP
    rcases hP with e | e
    · left; exact UInt16.toNat_inj.1 (by simpa [hc, HC.P] using e)
    · right; exact UInt16.lt_iff_toNat_lt.2 (by simpa [hc, HC.P] using e)

/-- With the envelope from the start of play: in its first 363 frames. -/
theorem pipe_dead {pages xs : List UInt8} (hp : pages.all (· &&& 1 == 1) = true) (hx : xs.all (fun v => 148 ≤ v && v ≤ 156) = true)
    {i l : Nat} {y : Ram} (hi : i + 1 < 364) (s : Steer y) (w : Way (40 * 256) 0 (i + 1) l y) (hL : 525 ≤ Scroll.screen y) :
    ¬ (pipeDead pages xs).Holds y :=
  pipe_need hp hx s hL (opening_place (by rwa [Nat.zero_add]) s hi)

end Smb.Level.Play

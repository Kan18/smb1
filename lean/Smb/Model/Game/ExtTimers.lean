import Smb.Model.Game.ExtCongr

/-!
# The timers row keeps `ExtRel` with `timersE`

Against `Smb.Model.Play.timersApply` (`Smb/Exec/Play/Timers.lean`), the model function of the timers row
(`FnsO.d.timers`, `Exec/Play/Step.lean`), from the row's input RAM:

* `timersApply_ext`: on `extCells` outside `$796`–`$79B`, `timersApply r` is `r`.
* `timersApply_timer`: on `$796`–`$79B`, `timersApply r` is `tdec (timersRuns r)` of `r`.
* `extRel_tick`: a RAM that differs from `r` on `extCells` only by `tdec c` on `$796`–`$79B` keeps `ExtRel` with
  `tickE c e`. `ExtRel` reads those cells only in `starFlagOf` (the found slot's timer, when `$746 ≥ 4`).
* `extRel_timers : ExtRel r e → ExtRel (timersApply r) (timersE e r)`. No side condition: off play `e = {}` has no
  star flag; below task 4 the timer is held as 0 and `tdec` keeps 0; a cell at 0 stays 0 (no wrap).
-/
namespace Smb.Model.Game
open Smb.Model.Play

def timerCells : List UInt16 := [0x796, 0x797, 0x798, 0x799, 0x79A, 0x79B]

theorem timersApply_low (r : Ram) (a : UInt16) (ha : a < 0x780) (h0 : a ≠ 0) (h9 : a ≠ 9) (h747 : a ≠ 0x747)
    (h77F : a ≠ 0x77F) : timersApply r a = r a := by
  have n : ∀ b : UInt16, 0x780 ≤ b → a ≠ b := fun b hb h => absurd (h ▸ ha) (UInt16.not_lt.mpr hb)
  have hn : ¬ (0x780 ≤ a) := UInt16.not_le.mpr ha
  simp [timersApply, rotApply, inc09, tDecN, tCtrl, n 0x7A7 (by decide), n 0x7A8 (by decide),
    n 0x7A9 (by decide), n 0x7AA (by decide), n 0x7AB (by decide), n 0x7AC (by decide), n 0x7AD (by decide),
    h0, h9, h747, h77F, hn]

/-- Every cell of `extCells` outside the timers lies below `$780` and is none of `$00`, `$09`, `$747`, `$77F`. -/
theorem ext_low : ∀ a ∈ extCells, a ∉ timerCells →
    a < 0x780 ∧ a ≠ 0 ∧ a ≠ 9 ∧ a ≠ 0x747 ∧ a ≠ 0x77F := by decide

theorem timersApply_ext (r : Ram) : ∀ a ∈ extCells, a ∉ timerCells → timersApply r a = r a := by
  intro a ha hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := ext_low a ha hn
  exact timersApply_low r a h1 h2 h3 h4 h5

theorem findSome_map' {α β γ : Type} (T : β → γ) (f : α → Option β) (g : α → Option γ) :
    ∀ l : List α, (∀ x ∈ l, g x = (f x).map T) → l.findSome? g = (l.findSome? f).map T
  | [], _ => rfl
  | x :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h x (by simp)]
    cases f x with
    | some b => rfl
    | none => exact findSome_map' T f g l fun y hy => h y (by simp [hy])

theorem timersApply_timer (r : Ram) : ∀ a ∈ timerCells, timersApply r a = tdec (timersRuns r) (r a) := by
  simp only [timerCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [timersApply, rotApply, inc09, tDecN, tCtrl, tTop, timersRuns, tdec] <;>
    by_cases h1 : r 0x776 &&& 1 = 0 <;> by_cases h2 : r 0x747 = 0 <;> by_cases h2' : r 0x747 - 1 = 0 <;>
    by_cases h3 : r 0x77F - 1 &&& 128 = 0 <;> simp [h1, h2, h2', h3]

theorem extRel_tick {r r₁ : Ram} {e : Ext} {c : Bool}
    (hA : ∀ a ∈ extCells, a ∉ timerCells → r₁ a = r a)
    (hB : ∀ a ∈ timerCells, r₁ a = tdec c (r a)) :
    ExtRel r e → ExtRel r₁ (tickE c e) := by
  have e00F : r₁ 0x00F = r 0x00F := hA _ (by decide) (by decide)
  have e010 : r₁ 0x010 = r 0x010 := hA _ (by decide) (by decide)
  have e011 : r₁ 0x011 = r 0x011 := hA _ (by decide) (by decide)
  have e012 : r₁ 0x012 = r 0x012 := hA _ (by decide) (by decide)
  have e013 : r₁ 0x013 = r 0x013 := hA _ (by decide) (by decide)
  have e014 : r₁ 0x014 = r 0x014 := hA _ (by decide) (by decide)
  have e016 : r₁ 0x016 = r 0x016 := hA _ (by decide) (by decide)
  have e017 : r₁ 0x017 = r 0x017 := hA _ (by decide) (by decide)
  have e018 : r₁ 0x018 = r 0x018 := hA _ (by decide) (by decide)
  have e019 : r₁ 0x019 = r 0x019 := hA _ (by decide) (by decide)
  have e01A : r₁ 0x01A = r 0x01A := hA _ (by decide) (by decide)
  have e01B : r₁ 0x01B = r 0x01B := hA _ (by decide) (by decide)
  have e01E : r₁ 0x01E = r 0x01E := hA _ (by decide) (by decide)
  have e01F : r₁ 0x01F = r 0x01F := hA _ (by decide) (by decide)
  have e020 : r₁ 0x020 = r 0x020 := hA _ (by decide) (by decide)
  have e021 : r₁ 0x021 = r 0x021 := hA _ (by decide) (by decide)
  have e022 : r₁ 0x022 = r 0x022 := hA _ (by decide) (by decide)
  have e023 : r₁ 0x023 = r 0x023 := hA _ (by decide) (by decide)
  have e026 : r₁ 0x026 = r 0x026 := hA _ (by decide) (by decide)
  have e027 : r₁ 0x027 = r 0x027 := hA _ (by decide) (by decide)
  have e039 : r₁ 0x039 = r 0x039 := hA _ (by decide) (by decide)
  have e058 : r₁ 0x058 = r 0x058 := hA _ (by decide) (by decide)
  have e059 : r₁ 0x059 = r 0x059 := hA _ (by decide) (by decide)
  have e05A : r₁ 0x05A = r 0x05A := hA _ (by decide) (by decide)
  have e05B : r₁ 0x05B = r 0x05B := hA _ (by decide) (by decide)
  have e05C : r₁ 0x05C = r 0x05C := hA _ (by decide) (by decide)
  have e06E : r₁ 0x06E = r 0x06E := hA _ (by decide) (by decide)
  have e06F : r₁ 0x06F = r 0x06F := hA _ (by decide) (by decide)
  have e070 : r₁ 0x070 = r 0x070 := hA _ (by decide) (by decide)
  have e071 : r₁ 0x071 = r 0x071 := hA _ (by decide) (by decide)
  have e072 : r₁ 0x072 = r 0x072 := hA _ (by decide) (by decide)
  have e073 : r₁ 0x073 = r 0x073 := hA _ (by decide) (by decide)
  have e087 : r₁ 0x087 = r 0x087 := hA _ (by decide) (by decide)
  have e088 : r₁ 0x088 = r 0x088 := hA _ (by decide) (by decide)
  have e089 : r₁ 0x089 = r 0x089 := hA _ (by decide) (by decide)
  have e08A : r₁ 0x08A = r 0x08A := hA _ (by decide) (by decide)
  have e08B : r₁ 0x08B = r 0x08B := hA _ (by decide) (by decide)
  have e08C : r₁ 0x08C = r 0x08C := hA _ (by decide) (by decide)
  have e0CF : r₁ 0x0CF = r 0x0CF := hA _ (by decide) (by decide)
  have e0D0 : r₁ 0x0D0 = r 0x0D0 := hA _ (by decide) (by decide)
  have e0D1 : r₁ 0x0D1 = r 0x0D1 := hA _ (by decide) (by decide)
  have e0D2 : r₁ 0x0D2 = r 0x0D2 := hA _ (by decide) (by decide)
  have e0D3 : r₁ 0x0D3 = r 0x0D3 := hA _ (by decide) (by decide)
  have e0D4 : r₁ 0x0D4 = r 0x0D4 := hA _ (by decide) (by decide)
  have e0E9 : r₁ 0x0E9 = r 0x0E9 := hA _ (by decide) (by decide)
  have e0EA : r₁ 0x0EA = r 0x0EA := hA _ (by decide) (by decide)
  have e3E4 : r₁ 0x3E4 = r 0x3E4 := hA _ (by decide) (by decide)
  have e3E5 : r₁ 0x3E5 = r 0x3E5 := hA _ (by decide) (by decide)
  have e3E6 : r₁ 0x3E6 = r 0x3E6 := hA _ (by decide) (by decide)
  have e3E7 : r₁ 0x3E7 = r 0x3E7 := hA _ (by decide) (by decide)
  have e3E8 : r₁ 0x3E8 = r 0x3E8 := hA _ (by decide) (by decide)
  have e3E9 : r₁ 0x3E9 = r 0x3E9 := hA _ (by decide) (by decide)
  have e3EC : r₁ 0x3EC = r 0x3EC := hA _ (by decide) (by decide)
  have e3ED : r₁ 0x3ED = r 0x3ED := hA _ (by decide) (by decide)
  have e401 : r₁ 0x401 = r 0x401 := hA _ (by decide) (by decide)
  have e402 : r₁ 0x402 = r 0x402 := hA _ (by decide) (by decide)
  have e403 : r₁ 0x403 = r 0x403 := hA _ (by decide) (by decide)
  have e404 : r₁ 0x404 = r 0x404 := hA _ (by decide) (by decide)
  have e405 : r₁ 0x405 = r 0x405 := hA _ (by decide) (by decide)
  have e6CC : r₁ 0x6CC = r 0x6CC := hA _ (by decide) (by decide)
  have e71B : r₁ 0x71B = r 0x71B := hA _ (by decide) (by decide)
  have e71D : r₁ 0x71D = r 0x71D := hA _ (by decide) (by decide)
  have e746 : r₁ 0x746 = r 0x746 := hA _ (by decide) (by decide)
  have e76A : r₁ 0x76A = r 0x76A := hA _ (by decide) (by decide)
  have e770 : r₁ 0x770 = r 0x770 := hA _ (by decide) (by decide)
  have e772 : r₁ 0x772 = r 0x772 := hA _ (by decide) (by decide)
  have t796 : r₁ 0x796 = tdec c (r 0x796) := hB _ (by decide)
  have t797 : r₁ 0x797 = tdec c (r 0x797) := hB _ (by decide)
  have t798 : r₁ 0x798 = tdec c (r 0x798) := hB _ (by decide)
  have t799 : r₁ 0x799 = tdec c (r 0x799) := hB _ (by decide)
  have t79A : r₁ 0x79A = tdec c (r 0x79A) := hB _ (by decide)
  have t79B : r₁ 0x79B = tdec c (r 0x79B) := hB _ (by decide)
  have hpp : playPhase r₁ = playPhase r := by simp only [playPhase, e770, e772]
  have kf : KoopaFree r₁ ↔ KoopaFree r := by
    unfold KoopaFree; rw [kfScan_congr e0E9 e0EA e6CC e76A e71B e71D]
  have fr : ∀ f, FrontRel r₁ f ↔ FrontRel r f := by
    intro f; cases f <;>
      simp only [FrontRel, slots5, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        evCap, hp, kf, UInt16.reduceAdd, e00F, e010, e011, e012, e013, e014, e016, e017, e018, e019, e01A, e01B, e01E, e01F, e020, e021, e022, e023, e026, e027, e039, e058, e059, e05A, e05B, e05C, e06E, e06F, e070, e071, e072, e073, e087, e088, e089, e08A, e08B, e08C, e0CF, e0D0, e0D1, e0D2, e0D3, e0D4, e0E9, e0EA, e3E4, e3E5, e3E6, e3E7, e3E8, e3E9, e3EC, e3ED, e401, e402, e403, e404, e405, e6CC, e71B, e71D, e746, e76A, e770, e772]
  have pr : ∀ u, PURel r₁ u ↔ PURel r u := by
    intro u; cases u <;> simp only [PURel, e00F, e010, e011, e012, e013, e014, e016, e017, e018, e019, e01A, e01B, e01E, e01F, e020, e021, e022, e023, e026, e027, e039, e058, e059, e05A, e05B, e05C, e06E, e06F, e070, e071, e072, e073, e087, e088, e089, e08A, e08B, e08C, e0CF, e0D0, e0D1, e0D2, e0D3, e0D4, e0E9, e0EA, e3E4, e3E5, e3E6, e3E7, e3E8, e3E9, e3EC, e3ED, e401, e402, e403, e404, e405, e6CC, e71B, e71D, e746, e76A, e770, e772]
  have bl : blocksOf r₁ = blocksOf r := by simp only [blocksOf, blockOf, UInt16.reduceAdd, e00F, e010, e011, e012, e013, e014, e016, e017, e018, e019, e01A, e01B, e01E, e01F, e020, e021, e022, e023, e026, e027, e039, e058, e059, e05A, e05B, e05C, e06E, e06F, e070, e071, e072, e073, e087, e088, e089, e08A, e08B, e08C, e0CF, e0D0, e0D1, e0D2, e0D3, e0D4, e0E9, e0EA, e3E4, e3E5, e3E6, e3E7, e3E8, e3E9, e3EC, e3ED, e401, e402, e403, e404, e405, e6CC, e71B, e71D, e746, e76A, e770, e772]
  have sf : starFlagOf r₁ = (starFlagOf r).map fun (s, y, t) => (s, y, tdec c t) := by
    unfold starFlagOf
    apply findSome_map'
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [UInt16.reduceAdd, e00F, e010, e011, e012, e013, e014, e016, e017, e018, e019, e01A, e01B, e01E, e01F, e020, e021, e022, e023, e026, e027, e039, e058, e059, e05A, e05B, e05C, e06E, e06F, e070, e071, e072, e073, e087, e088, e089, e08A, e08B, e08C, e0CF, e0D0, e0D1, e0D2, e0D3, e0D4, e0E9, e0EA, e3E4, e3E5, e3E6, e3E7, e3E8, e3E9, e3EC, e3ED, e401, e402, e403, e404, e405, e6CC, e71B, e71D, e746, e76A, e770, e772, t796, t797, t798, t799, t79A, t79B] <;>
      split <;> simp only [Option.map_some, Option.map_none] <;> split <;> simp [tdec]
  intro h
  unfold ExtRel at h ⊢
  rw [hpp]
  by_cases hp : playPhase r = true
  · rw [if_pos hp] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨(fr _).2 h1, (pr _).2 h2, by simp only [tickE, h3, sf], by simp only [tickE, h4, bl]⟩
  · rw [if_neg hp] at h ⊢
    subst h; rfl

/-- **The timers row keeps `ExtRel`**, with `timersE` from the row's input. -/
theorem extRel_timers {r : Ram} {e : Ext} (h : ExtRel r e) : ExtRel (timersApply r) (timersE e r) :=
  extRel_tick (timersApply_ext r) (timersApply_timer r) h

end Smb.Model.Game

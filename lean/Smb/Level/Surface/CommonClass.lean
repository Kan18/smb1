import Smb.Level.Surface.CommonGrab
import Smb.Level.Surface.CommonGives
import Smb.Level.Surface.CommonSet

/-!
# 1943, from the common class and a Mario who has been hit

`Every Set Sick Leap`: the class `X` of `Wide.bound_of_common`. Before charge 1416 he is in normal control in front of the pole (`Path`), or he has been hit (`Sick`), or control is back but a jump from the floor is still
waiting (`Leap`), and `Set` is carried beside all three; or he is dying; or he has taken the pole or is in a pipe or a hole, where nothing more is asked.

`Missing`: what is still asked for. `every_start`, `every_next`, `gives`, `takes`, `costly`: the premises of `bound_of_common` from it.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (AtStairs)
open Smb.Level.Surface.Wide (Moded Gives Takes Costly Paid Clocks)
open Smb.Level.Surface.Home (Hold HoldW)

variable {n q : Nat} {c c' : Plan.Core} {Set : Smb.Level.Cls} {Sick Leap : Nat → Nat → Plan.Core → Prop}

/-- **The class.** -/
def Every (Set : Smb.Level.Cls) (Sick Leap : Nat → Nat → Plan.Core → Prop) : Smb.Level.Cls := fun q c =>
  1416 ≤ q ∨ Off c.p.ram ∨ Dying c ∨ Set q c ∧ ∃ n, Path n q c ∨ Sick n q c ∨ Leap n q c

/-- **It is late**, at charge `q`: by the charges (`A`), or by the moves of `$77F` (`N`) and the timer together. -/
def Late (A N q : Nat) (r : Ram) : Prop := A ≤ q ∨ ∃ n, N ≤ n ∧ n + 19 ≤ q ∧ r 0x77F = phase n ∧ 10043 ≤ Play.left r + n

/-- **What is still asked for.** -/
structure Missing (Set : Smb.Level.Cls) (Sick Leap : Nat → Nat → Plan.Core → Prop) : Prop where
  given : ∀ q < 1416, Given q (Set q)
  /-- What is carried beside the class (`Kept`): it holds when he comes out of the exit pipe, -/
  set : ∀ {q c}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → Set q c
  /-- and a tick keeps it. -/
  stays : ∀ {n q c c'}, q < 1415 → Set q c → Path n q c ∨ Sick n q c ∨ Leap n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) → Set (q + 1) c'
  /-- He has been hit: neither control nor death. -/
  sick : ∀ {n q c}, Sick n q c → c.p.ram 0x0E = 0xA
  /-- The tick in which he is hit. -/
  hit : ∀ {n q c c'}, q < 1415 → Set q c → Path n q c → Tick oneOne c 1 c' → Hits.Out c'.p.ram → Dying c' ∨ ∃ n', Sick n' (q + 1) c'
  /-- A tick while he is hurt. -/
  heals : ∀ {n q c c'}, q < 1416 → Set q c → Sick n q c → Tick oneOne c 1 c' → Dying c' ∨ ∃ n', Path n' (q + 1) c' ∨ Sick n' (q + 1) c' ∨ Leap n' (q + 1) c'
  /-- Control is back and a jump is waiting: he is left of pixel 3130, -/
  waits : ∀ {n q c}, Leap n q c → c.p.ram 0x0E = 8 ∧ placeR c.p.ram < 801280
  /-- a tick from there does not take him to the pole, -/
  misses : ∀ {n q c c'}, Leap n q c → Tick oneOne c 1 c' → ¬ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5)
  /-- and it ends in one of the three, or he is dying or down. -/
  springs : ∀ {n q c c'}, q < 1415 → Set q c → Leap n q c → Tick oneOne c 1 c' →
    Dying c' ∨ (c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6) ∨ ∃ n', Path n' (q + 1) c' ∨ Sick n' (q + 1) c' ∨ Leap n' (q + 1) c'
  /-- In front of a grab the stage at the pole is set. -/
  stage : ∀ {n q c c'}, q < 1416 → Set q c → Path n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → Steer.Stage c.p.ram
  /-- Behind it, with the screen far behind him: a low grab finds the stairs in the buffer, -/
  stairs : ∀ {n q c c'}, q < 1416 → Set q c → Path n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → 0xA2 ≤ c'.p.ram 0xCE → AtStairs c'.p.ram
  /-- and a high one comes late. -/
  late : ∀ {n q c c'}, q < 1416 → Set q c → Path n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → c'.p.ram 0xCE < 0xA2 → (hc c'.p.ram).L ≤ 0xB6A →
    Late 1349 1306 (q + 1) c'.p.ram ∨ 0xB68 ≤ (hc c'.p.ram).L ∧ Late 1324 1281 (q + 1) c'.p.ram
  /-- `$77F` counts down from `$14` by then. -/
  small : ∀ {n q c c'}, q < 1416 → Set q c → Path n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → c'.p.ram 0x77F ≤ 0x14

theorem Path.few (h : Path n q c) (hq : q < 1416) : n ≤ 400 := by have := h.roamed.clock; omega

/-- It holds behind the exit pipe. -/
theorem every_start (M : Missing Set Sick Leap) (hq : 1015 ≤ q) (l : Unit.Departs q c.p.ram) (h : Risen c) : Every Set Sick Leap q c :=
  .inr (.inr (.inr ⟨M.set hq l h, 0, .inl (h.path hq l.time)⟩))

/-- In normal control, or interrupted, before charge 1416. -/
theorem Every.known (h : Every Set Sick Leap q c) (hq : q < 1416) (m : Moded c.p.ram) : Dying c ∨ Set q c ∧ ∃ n, Path n q c ∨ Sick n q c ∨ Leap n q c := by
  rcases h with h | h | h | h
  · omega
  · unfold Off at h; unfold Moded at m
    rcases h with h | h | h | h <;> rw [h] at m <;> exact absurd m (by decide)
  · exact .inl h
  · exact .inr h

/-- What the ten moves ask for: normal control with everything. -/
def Fine (Set : Smb.Level.Cls) : Smb.Level.Cls := fun q c => Set q c ∧ ∃ n, Path n q c

theorem Missing.mode (M : Missing Set Sick Leap) (h : Path n q c ∨ Sick n q c ∨ Leap n q c) : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA :=
  h.elim (fun h => .inl h.play.mode) (·.elim (fun h => .inr (M.sick h)) fun h => .inl (M.waits h).1)

theorem Every.path (M : Missing Set Sick Leap) (h : Every Set Sick Leap q c) (hq : q < 1416) (e8 : c.p.ram 0x0E = 8) (far : 801280 ≤ placeR c.p.ram) : Fine Set q c := by
  rcases h.known hq (.inl e8) with h | ⟨s, n, h | h | h⟩
  · exact absurd (h.does.symm.trans e8) (by decide)
  · exact ⟨s, n, h⟩
  · exact absurd ((M.sick h).symm.trans e8) (by decide)
  · have := (M.waits h).2; omega

/-- **A tick keeps it.** -/
theorem every_next (M : Missing Set Sick Leap) (h : Every Set Sick Leap q c) (g : ¬ Gone c.p.ram) (e5 : c.p.ram 0x0E ≠ 5) (t : Tick oneOne c 1 c') : Every Set Sick Leap (q + 1) c' := by
  by_cases hq : 1415 ≤ q
  · exact .inl (by omega)
  by_cases off : Off c'.p.ram
  · exact .inr (.inl off)
  rcases h with h | h | h | ⟨s, n, h⟩
  · omega
  · exfalso; unfold Gone Leaves at g; unfold Off at h
    rcases h with h | h | h | h <;> rw [h] at g e5 <;> first | exact absurd rfl e5 | exact g (by decide)
  · exact (h.next t).elim (fun h => .inr (.inr (.inl h))) fun h => absurd (.inr (.inr (.inr h))) off
  have s' := M.stays (by omega) s h t
  have on (h : ∃ n', Path n' (q + 1) c' ∨ Sick n' (q + 1) c' ∨ Leap n' (q + 1) c') : Every Set Sick Leap (q + 1) c' := by
    obtain ⟨n', h⟩ := h; exact .inr (.inr (.inr ⟨s' (M.mode h), n', h⟩))
  have dies (h : Dying c') : Every Set Sick Leap (q + 1) c' := .inr (.inr (.inl h))
  rcases h with h | h | h
  · have k := (h.next (M.given _ (by omega)) s (by have := h.few (by omega); omega)).2 1 c' t
    cases k.2 with
    | on h => obtain ⟨n', _, h⟩ := h; exact on ⟨n', .inl h⟩
    | hurt _ o => exact (M.hit (by omega) s h t o).elim dies fun ⟨n', h⟩ => on ⟨n', .inr (.inl h)⟩
    | leaves d => exact absurd (d.elim .inl fun d => .inr (.inr (.inr d))) off
    | grabs d => exact absurd (d.elim (fun d => .inr (.inl d)) fun d => .inr (.inr (.inl d))) off
  · exact (M.heals (by omega) s h t).elim dies on
  · exact (M.springs (by omega) s h t).elim dies (·.elim (fun d => absurd (d.elim .inl fun d => .inr (.inr (.inr d))) off) on)

/-! ## The premises of `bound_of_common` -/

theorem gives (M : Missing Set Sick Leap) (nx : ∀ {q c c'}, Every Set Sick Leap q c → c.p.ram 0x0E = 8 → Tick oneOne c 1 c' → Every Set Sick Leap (q + 1) c') :
    Gives (Every Set Sick Leap) (Fine Set) where
  sure x hq e8 far := x.path M hq e8 far
  goes x f hq e8 t e8' := by
    obtain ⟨s, n, h⟩ := f
    have k := (h.next (M.given _ (by omega)) s (by have := h.few (by omega); omega)).2 1 _ t
    cases k.2 with
    | on h' => obtain ⟨n', _, h'⟩ := h'; exact ⟨M.stays hq s (.inl h) t (.inl e8'), n', h'⟩
    | hurt _ o => unfold Hits.Out at o; rw [e8'] at o; exact absurd o (by decide)
    | leaves d => rw [e8'] at d; exact absurd d (by decide)
    | grabs d => rw [e8'] at d; exact absurd d (by decide)
  fit f hq e8 lo g := by obtain ⟨s, n, h⟩ := f; exact h.fit8 (M.given _ (by omega)) s lo g
  maps f hq e8 := by obtain ⟨_, n, h⟩ := f; exact h.maps
  rove f hq e8 := by obtain ⟨_, n, h⟩ := f; exact h.rove
  herd f hq e8 := by obtain ⟨_, n, h⟩ := f; exact h.herded hq
  brisk f hq e8 one lo := by obtain ⟨_, n, h⟩ := f; exact h.brisk (by have := h.few hq; omega) one lo
  wider x f hq e8 lo g t e8' := by
    obtain ⟨s, n, h⟩ := f
    have k := (h.next (M.given _ (by omega)) s (by have := h.few (by omega); omega)).2 1 _ t
    cases k.2 with
    | on h' => obtain ⟨n', _, h'⟩ := h'; exact h.wider t e8' h'.way.left lo g
    | hurt _ o => unfold Hits.Out at o; rw [e8'] at o; exact absurd o (by decide)
    | leaves d => rw [e8'] at d; exact absurd d (by decide)
    | grabs d => rw [e8'] at d; exact absurd d (by decide)

theorem takes (M : Missing Set Sick Leap) : Takes (Fine Set) where
  high hq _ seen near f t C _ y := by
    obtain ⟨s, n, h⟩ := f
    have G := h.hangs (M.given _ (by omega)) s (by have := h.few hq; omega) (M.stage hq s h t C.on) t C.on
    exact G.high (a := 0) (L := 10000) (U := 0) ⟨C.entry, C.aligned, C.untouched, C.up, by omega, C.clock, by omega⟩ (by rw [screen_left] at seen; omega) y
  low hq _ seen near f t C _ y := by
    obtain ⟨s, n, h⟩ := f
    have G := h.hangs (M.given _ (by omega)) s (by have := h.few hq; omega) (M.stage hq s h t C.on) t C.on
    exact G.low (a := 0) (L := 10000) (U := 0) ⟨C.entry, C.aligned, C.untouched, C.up, by omega, C.clock, by omega⟩ (by rw [screen_left] at seen; omega) y

/-- **How late a grab that costs `k` moves has to be.** -/
def Suits (k A N : Nat) : Prop := (k = 61 ∧ A = 1349 ∧ N = 1306) ∨ (k = 85 ∧ A = 1324 ∧ N = 1281)

theorem paid {L U a p k A N : Nat} (S : Suits k A N) (K : Clocks a L U p c) (small : c.p.ram 0x77F ≤ 0x14) (h : Hold k p c) (l : Late A N p c.p.ram) (hL : 10000 ≤ L := by decide) : Paid p c := by
  have k24 := K.small
  have cl := K.clock
  unfold Suits at S
  rcases l with l | ⟨n, n1, n2, n3, n4⟩
  · unfold Play.left at cl
    exact .inr ⟨by omega, by unfold Play.left; omega, k24, k, ⟨h, by omega, small⟩, by omega⟩
  · unfold Play.left at n4
    exact .inl ⟨by omega, k, h, n, n2, n3, by omega⟩

theorem costly (M : Missing Set Sick Leap) : Costly (Every Set Sick Leap) := by
  intro q c c' hq x _ m t K on
  rcases x.known hq m with h | ⟨s, n, h | h | h⟩
  · exfalso
    rcases h.next t with k | k
    · rcases on with o | o <;> exact absurd (k.does.symm.trans o) (by decide)
    · rcases on with o | o <;> exact absurd (k.symm.trans o) (by decide)
  · have G := h.hangs (M.given _ (by omega)) s (by have := h.few hq; omega) (M.stage hq s h t on) t on
    have lo := h.roamed.clock
    have small := M.small hq s h t on
    have rim := G.hung.own.rim
    rcases u8_split (c'.p.ram 0xCE) 0xA2 with y | y
    · by_cases b : 0xB6B ≤ (hc c'.p.ram).L
      · exact .inl ⟨(G.hung.high_held (q := q + 1) G.left K.entry K.aligned K.up K.untouched y ⟨b, UInt16.le_iff_toNat_le.2 (Nat.le_trans G.upTo (by decide))⟩).mono (by decide), by omega, small⟩
      · have b : (hc c'.p.ram).L ≤ 0xB6A := by generalize (hc c'.p.ram).L = u at *; bv_decide
        rcases M.late hq s h t on y b with l | ⟨far, l⟩
        · exact .inr (paid (.inl ⟨rfl, rfl, rfl⟩) K small (G.hung.high_back G.left K.entry K.aligned K.up K.untouched y b) l)
        · exact .inr (paid (.inr ⟨rfl, rfl, rfl⟩) K small (G.hung.high_far G.left K.entry K.aligned K.up K.untouched y far b) l)
    · exact .inl ⟨G.hung.low_held G.left K.entry K.aligned K.up K.untouched y (UInt16.le_iff_toNat_le.2 (Nat.le_trans G.upTo (by decide))) (M.stairs hq s h t on y), by omega, small⟩
  · exfalso
    rcases M.heals hq s h t with k | ⟨_, k⟩
    · rcases on with o | o <;> exact absurd (k.does.symm.trans o) (by decide)
    · rcases M.mode k with e | e <;> rcases on with o | o <;> exact absurd (e.symm.trans o) (by decide)
  · exact absurd on (M.misses h t)

/-- **1943 from what is missing.** -/
theorem bound_of_missing (M : Missing Set Sick Leap) : Smb.Plan.CpuCleanBound 1943 := by
  have A : CarriedOn (Every Set Sick Leap) := ⟨fun hq l h => every_start M hq l h, fun x g t => every_next M x g (fun e => g (by unfold Gone Leaves; rw [e]; decide)) t⟩
  exact Wide.bound_of_common A (gives M fun x e8 t => A.next x (by unfold Gone Leaves; rw [e8]; decide) t) (takes M) (costly M)

#print axioms bound_of_missing
#print axioms gives
#print axioms takes
#print axioms costly

end Smb.Level.Surface.Common

import Smb.Level.Surface.EightSome
import Smb.Level.Surface.EightNext
import Smb.Level.Surface.FairLater

/-!
# `Fit8` from frame to frame

`Fit8` alone does not carry itself: his distance from the left edge of the screen and, above the screen, his height may lose some pixels in every frame. `Room8 k` is what is carried
for that: the room that is left for the `8 - k` frames to come. In one frame the distance changes by at most 4 pixels (3 by the movement with the scrolling, 1 by a push), and the height
by at most 9. `Eight.fit`: from `Eight k n`, `Fit8` and `Room8 k`, a tick that is paused or a step of the path ends with `Fit8` and `Room8` again; his footing behind
a step comes from the collision, for which `Mapping` is asked in front of the tick, and the map (`Ground`) behind a step is an argument. `$755`, by which the game decides whether to scroll, is not needed: the screen only follows a movement to the right, and by no more than that.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Stride Smb.Level.Fall
open Smb.Bound Smb.Bound.SpeedLink Smb.Bound.SpeedPlay
open Smb.Routine.EnemyBox (at16)

variable {r s q e : Ram} {k n : Nat}

/-- **The room left**: `4 (8 - k)` pixels to the bounds of `Inside`, and `9 (8 - k)` to the bound above the screen. -/
structure Room8 (k : Nat) (r : Ram) : Prop where
  left : 36 ≤ (hc r).D.toNat + 4 * k
  right : (hc r).D.toNat ≤ 204 + 4 * k
  top : r 0xB5 = 0 → 81 ≤ (r 0xCE).toNat + 9 * k

/-! ## The distance from the screen's left edge -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The screen follows a movement to the right, by no more than that. -/
theorem room_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236) :
    let b := scC (mvC a v) lock lr
    a.D ≤ b.D + 3 ∧ b.D ≤ a.D + 3 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

private theorem wide_c {a b : UInt16} (i : a ≤ 236) (h1 : a ≤ b + 3) (h2 : b ≤ a + 3) (j : b ≤ 239) : a.toNat ≤ b.toNat + 3 ∧ b.toNat ≤ a.toNat + 3 := by
  have i := UInt16.le_iff_toNat_le.1 i
  have j := UInt16.le_iff_toNat_le.1 j
  have h1 := UInt16.le_iff_toNat_le.1 h1
  have h2 := UInt16.le_iff_toNat_le.1 h2
  simp only [UInt16.toNat_add, show (236 : UInt16).toNat = 236 from rfl, show (239 : UInt16).toNat = 239 from rfl, show (3 : UInt16).toNat = 3 from rfl] at *
  omega

/-- What his movement does to the cells of `hc`. -/
structure Rim (s q : Ram) : Prop where
  edge : Stride.edge (hc q) = true
  speed : speedOk (q 0x57) = true
  near : 1 ≤ (hc q).D.toNat ∧ (hc q).D.toNat ≤ 239
  room : (hc s).D.toNat ≤ (hc q).D.toNat + 3 ∧ (hc q).D.toNat ≤ (hc s).D.toNat + 3

theorem Fit8.rim (f : Fit8 r) (m : late.Mem r) (h : Same r s) (mv : AgreeM q (moveRam s)) : Rim s q := by
  have d := h.dry (mem_dry m).1
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have i := h.inside f.inside
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move d.spring
  have k := inside_c (hc s) (Stride.speed s) lock lr (Stride.speed_ok sp) ed wo i
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  have ro := room_c (hc s) (Stride.speed s) lock lr (Stride.speed_ok sp) ed wo i
  simp only at k st ro
  rw [← hm] at k st ro
  have eD : (hc q).D = (hc (moveRam s)).D := by
    show at16 (q 0x6D) (q 0x86) - at16 (q 0x71A) (q 0x71C) = _
    rw [mv 0x6D (by decide), mv 0x86 (by decide), mv 0x71A (by decide), mv 0x71C (by decide)]; rfl
  have eE : Stride.edge (hc q) = Stride.edge (hc (moveRam s)) := by
    show ((at16 (q 0x71B) (q 0x71D) == at16 (q 0x71A) (q 0x71C) + 255) && q 0x3A1 == 0) = _
    rw [mv 0x71B (by decide), mv 0x71D (by decide), mv 0x71A (by decide), mv 0x71C (by decide), mv 0x3A1 (by decide)]; rfl
  have w := wide_c i.2 ro.1 ro.2 k.2.2.2
  refine ⟨eE.trans st.2.1, ?_, ?_, ?_⟩
  · rw [mv 0x57 (by decide), show moveRam s 0x57 = Stride.speed s from k.1]; exact Stride.speed_ok sp
  · rw [eD]; exact ⟨UInt16.le_iff_toNat_le.1 k.2.2.1, UInt16.le_iff_toNat_le.1 k.2.2.2⟩
  · rw [eD]; exact w

/-- A push moves him by a pixel, and the screen's edge stays. -/
theorem Held8.near (h : Held8 q e) (i : 1 ≤ (hc q).D.toNat ∧ (hc q).D.toNat ≤ 239) (lo : 3000 ≤ Push.px q) (hi : Push.px q < 4096) :
    (hc q).D.toNat ≤ (hc e).D.toNat + 1 ∧ (hc e).D.toNat ≤ (hc q).D.toNat + 1 := by
  have dq : (hc q).D = at16 (q 0x6D) (q 0x86) - at16 (q 0x71A) (q 0x71C) := rfl
  have de : (hc e).D = at16 (e 0x6D) (e 0x86) - at16 (q 0x71A) (q 0x71C) := by
    rw [← h.seen 0x71A (by decide), ← h.seen 0x71C (by decide)]; rfl
  have nq := px_at q
  have ne := px_at e
  have b := h.side.2
  rw [dq] at i ⊢
  rw [de]
  have l := (at16 (q 0x71A) (q 0x71C)).toNat_lt
  simp only [UInt16.toNat_sub] at i ⊢
  omega

theorem Held8.edge (h : Held8 q e) (i : Stride.edge (hc q) = true) : Stride.edge (hc e) = true := by
  have : Stride.edge (hc e) = Stride.edge (hc q) := by
    show ((at16 (e 0x71B) (e 0x71D) == at16 (e 0x71A) (e 0x71C) + 255) && e 0x3A1 == 0) = _
    rw [h.seen 0x71B (by decide), h.seen 0x71D (by decide), h.seen 0x71A (by decide), h.seen 0x71C (by decide), h.seen 0x3A1 (by decide)]; rfl
  exact this.trans i

theorem Held8.fast (h : Held8 q e) (i : speedOk (q 0x57) = true) : speedOk (e 0x57) = true := by
  rcases h.speed with k | k <;> rw [k]
  · exact i
  · decide

/-! ## The height above the screen -/

private theorem top_c {h c m c' m' : UInt8} (p : h ≤ 1) (n : high24 h c m ≤ high24 0 c' m' + 0x900) : (h = 1 ∧ 0xF6 ≤ c') ∨ (h = 0 ∧ (c ≤ c' ∨ c - c' ≤ 9)) := by
  unfold high24 at n; bv_decide

/-- In one frame he rises by at most 9 pixels above the screen. -/
theorem sink_rise (k : Sink s q) (z : q 0xB5 = 0) : (s 0xB5 = 1 ∧ 0xF6 ≤ q 0xCE) ∨ (s 0xB5 = 0 ∧ (s 0xCE).toNat ≤ (q 0xCE).toNat + 9) := by
  have p := page_tall (c := s 0xCE) (m := s 0x416) k.page
  have e : tall q = tall (moveRam s) := tall_congr fun i hi => k.move i (by revert i; decide)
  have n := (tall_move k.dry k.engine k.state k.speed (UInt32.le_trans (by decide) p.1) (UInt32.le_trans p.2 (by decide))).2
  rw [← e] at n
  unfold tall at n
  rw [z] at n
  rcases top_c k.page n with t | ⟨h, t | t⟩
  · exact .inl t
  · exact .inr ⟨h, by have := UInt8.le_iff_toNat_le.1 t; omega⟩
  · refine .inr ⟨h, ?_⟩
    have := UInt8.le_iff_toNat_le.1 t
    have a := (s 0xCE).toNat_lt
    have b := (q 0xCE).toNat_lt
    simp only [UInt8.toNat_sub, show (9 : UInt8).toNat = 9 from rfl] at this
    omega

/-! ## A step of the path -/

/-- **The room behind a step.** -/
theorem Room8.step (R : Room8 k r) (f : Fit8 r) (m : late.Mem r) (h : Same r s) (real : Real s q e) (hd : Held8 q e) (lo : 768768 ≤ placeR q) (hi : placeR q < 1048576) :
    Room8 (k + 1) e := by
  have i := f.rim m h real.sink.move
  have pq : 3000 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have b := hd.near i.near pq.1 pq.2
  have eD : (hc s).D = (hc r).D := by rw [h.hc]; rfl
  have a := i.room
  rw [eD] at a
  obtain ⟨l, u, t⟩ := R
  refine ⟨by omega, by omega, fun z => ?_⟩
  have z' : q 0xB5 = 0 := hd.page.symm.trans z
  rw [hd.sky z']
  rcases sink_rise real.sink z' with ⟨_, c⟩ | ⟨p, c⟩
  · have := UInt8.le_iff_toNat_le.1 c
    simp only [show (0xF6 : UInt8).toNat = 246 from rfl] at this; omega
  · have := t ((h _ (by decide)).symm.trans p)
    rw [h 0xCE (by decide)] at c; omega

theorem Room8.inside (R : Room8 k r) (hk : k ≤ 8) : Inside r := by
  have l := R.left
  have u := R.right
  exact ⟨UInt16.le_iff_toNat_le.2 (by simp only [show (4 : UInt16).toNat = 4 from rfl]; omega), UInt16.le_iff_toNat_le.2 (by simp only [show (236 : UInt16).toNat = 236 from rfl]; omega)⟩

private theorem world_c {p l : UInt16} (a : 4 ≤ p - l ∧ p - l ≤ 236) (lo : 3000 ≤ p) (hi : p < 4096) : l < 0xFF00 := by bv_decide

theorem world_of (i : Inside r) (lo : 768768 ≤ placeR r) (hi : placeR r < 1048576) : (hc r).L < 0xFF00 := by
  have pq : 3000 ≤ Push.px r ∧ Push.px r < 4096 := by
    have := (r 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have n := px_at r
  refine world_c (p := at16 (r 0x6D) (r 0x86)) i ?_ ?_
  · rw [UInt16.le_iff_toNat_le, n]; exact pq.1
  · rw [UInt16.lt_iff_toNat_lt, n]; exact pq.2

/-- `Fit8` and `Room8` say nothing of what a paused frame changes. -/
theorem Fit8.same (f : Fit8 r) (h : Same r s) : Fit8 s where
  airy := f.air h
  state := by rw [h _ (by decide)]; exact f.state
  grounded := f.ground h
  speed := by rw [h _ (by decide)]; exact f.speed
  edge := by rw [h.edge]; exact f.edge
  world := by rw [h.left]; exact f.world
  inside := h.inside f.inside
  page := by rw [h _ (by decide)]; exact f.page
  top z := by rw [h 0xCE (by decide)]; exact f.top ((h _ (by decide)).symm.trans z)
  map p := h.ground (f.map (by rwa [show placeR s = placeR r from congrArg Foot.p h.foot] at p))
theorem Room8.same (R : Room8 k r) (h : Same r s) : Room8 k s := by
  have eD : (hc s).D = (hc r).D := by rw [h.hc]; rfl
  exact ⟨by rw [eD]; exact R.left, by rw [eD]; exact R.right, fun z => by rw [h 0xCE (by decide)]; exact R.top ((h _ (by decide)).symm.trans z)⟩

/-- `Eight` with all that a frame asks for, and that he started from below pixel 3152.7. -/
structure Fitted (k n : Nat) (c : Plan.Core) : Prop where
  eight : Eight k n c
  fit : Fit8 c.p.ram
  room : Room8 k c.p.ram
  lane : TrailBelow 807088 k c.p.ram

/-- How a tick from `Fitted` ends, as `Next8`. -/
inductive Then8 (k n : Nat) (c c' : Plan.Core) : Prop
  | paused (h : Fitted k n c') (same : Same c.p.ram c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09)
  | goes (h : Fitted (k + 1) (n + 1) c') (s q : Ram) (same : Same c.p.ram s) (real : Real s q c'.p.ram) (held : Held8 q c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09 + 1)
  | hurt (herd : Herd (n + 1) (n + 1) c'.p.ram) (h : Hurt c'.p.ram)
  | leaves (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  | grabs (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (high : c'.p.ram 0xCE < 0xA2)

/-- **One tick keeps `Fit8`**, given the map in front of it (`Mapping`) and behind a step of the path (`mapped`). -/
theorem Fitted.tick (hk : k < 8) (hn : n ≤ 401) {c : Plan.Core} (h : Fitted k n c) (mp : Mapping c.p.ram)
    (mapped : ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → 802176 ≤ placeR c'.p.ram → Ground c'.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Then8 k n c c' := by
  obtain ⟨E, f, R, L⟩ := h
  have t := E.tick hk hn f mp
  have snd := Falling.sound_frame Falling.run_checked Falling.later Falling.later_else (by omega : n ≤ 5000) E.entry ⟨⟨f.airy, f.state⟩, ⟨E.does, E.free, E.size⟩, E.rested⟩ E.herd
  refine ⟨t.1, fun m c' x => ?_⟩
  obtain ⟨one, en, y⟩ := t.2 m c' x
  refine ⟨one, en, ?_⟩
  cases y with
  | paused h same nine => exact .paused ⟨h, f.same same, R.same same, L.paused same.alike⟩ same nine
  | goes h s q same real held nine foot =>
    have S : Falling.Sound c'.p.ram := (snd.2 m c' x).2.ram.2.2.resolve_right fun k => k h.does
    have lo := E.low
    have hi := E.high
    have lo' := h.low
    have hi' := h.high
    have mem := E.entry.ram.mem
    have rm := f.rim mem same real.sink.move
    have pq : 768768 ≤ placeR q ∧ placeR q < 1048576 := by
      obtain ⟨a, b⟩ := held.side
      have := (q 0x400).toNat_lt
      have := (c'.p.ram 0x400).toNat_lt
      rw [px_place] at lo' hi' ⊢; omega
    have R' := R.step f mem same real held pq.1 pq.2
    have i := R'.inside (by omega)
    refine .goes ⟨h, ?_, R', L.next same.alike real⟩ s q same real held nine
    exact {
      airy := S.aloft.toAiry
      state := S.aloft.state
      grounded := foot
      speed := held.fast rm.speed
      edge := held.edge rm.edge
      world := world_of i (by omega) (by omega)
      inside := i
      page := by rw [held.page]; exact real.sink.page'
      top := fun z => by
        have := R'.top z
        rw [UInt8.le_iff_toNat_le]; simp only [show (9 : UInt8).toNat = 9 from rfl]; omega
      map := mapped m c' x h.does }
  | hurt a b => exact .hurt a b
  | leaves a b => exact .leaves a b
  | grabs a b d => exact .grabs a b d

/-! ## It is not empty -/

theorem some_room : Room8 0 someRam := ⟨by native_decide, by native_decide, fun h => absurd h (by native_decide)⟩
attribute [local irreducible] someRam romB in
theorem fitted_nonempty (n : Nat) : ∃ c : Plan.Core, Fitted 0 n c :=
  have e := eight_some some_state n
  ⟨someState, e.1, e.2, some_state.1 ▸ some_room, some_state.1 ▸ .start ⟨by rw [some_place]; omega, fun _ => .inl (by rw [some_place]; omega)⟩⟩

#print axioms Fitted.tick
#print axioms fitted_nonempty
end Smb.Level.Surface.Steer

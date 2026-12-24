import Smb.Level.Surface.StrollPoleFrame
import Smb.Level.Surface.CastleHigh

/-!
# From the pole with `$0E` = 5 to its foot, counted

`cling_leg`: he comes off the pole at pixel `$C6B` after exactly as many moves of `$77F` as `$789` says (`togo`): what is left of it, and 24 more
if he is still at `$C59`. Behind it he is at `PoleFoot`, where `clear_frame` begins. `slid_leg`: behind a slide `$789` is 0, so that is 25 moves.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {r e : Ram} {y : UInt8} {s : Ram}

/-- **On the pole with `$0E` = 5.** `y`: the height at which he will come off; `s`: what the frames on the pole leave alone (`poleKept`) is compared with it. -/
structure PoleTop (y : UInt8) (s : Ram) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  state : Cling c.p.ram
  level : settled (c.p.ram 0xCE) = y
  kept : ∀ a ∈ poleKept, c.p.ram a = s a

/-- **Off the pole**, at rest at pixel `$C6B`. -/
structure PoleFoot (y : UInt8) (s : Ram) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  state : Foot c.p.ram
  level : c.p.ram 0xCE = y
  kept : ∀ a ∈ poleKept, c.p.ram a = s a

/-- The moves of `$77F` until he comes off. -/
def togo (r : Ram) : Nat := (if r 0x86 = 0x59 then 24 else 0) + max 1 (r 0x789).toNat

theorem settled_twice (v : UInt8) : settled (settled v) = settled v :=
  (by native_decide : ∀ v ∈ allBytes, settled (settled v) = settled v) v (Play.mem_allBytes v)

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

/-- **One frame**: a pause, a move on the pole, or he is off and it was the last. -/
theorem PoleTop.next {c : Plan.Core} (h : PoleTop y s c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((PoleTop y s c' ∧ togo c'.p.ram = togo c.p.ram ∧ Phased N E (q + 1) c'.p.ram) ∨ (PoleTop y s c' ∧ togo c'.p.ram + 1 = togo c.p.ram ∧ Phased (N + 1) E (q + 1) c'.p.ram) ∨
        (PoleFoot y s c' ∧ togo c.p.ram = 1 ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have x := cling_frame h.entry coins h.state
  have v := Unit.Area.walks last_fits h.entry h.untouched h.free h.state.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := v.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2 with
  | paused k st' =>
    have k {a : UInt16} (ha : a ∈ poleAll) := k a ha
    have in_ : ∀ a ∈ poleKept, a ∈ poleAll := by decide
    obtain ⟨m, h1, h2, h3⟩ := ph
    refine .inl ⟨⟨e', al, st.untouched st'.task, (k (by decide)).trans h.up, (k (by decide)).trans h.free, st', by rw [k (by decide)]; exact h.level, fun a ha => (k (in_ a ha)).trans (h.kept a ha)⟩,
      ?_, m, h1, by omega, (k (by decide)).trans h3⟩
    unfold togo; rw [k (a := 0x86) (by decide), k (a := 0x789) (by decide)]
  | moved tick k ce mv =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    have up' : c'.p.ram 0x759 = 0 := (k _ (by decide)).trans h.up
    have kept' : ∀ a ∈ poleKept, c'.p.ram a = s a := fun a ha => (k a ha).trans (h.kept a ha)
    have ph' : Phased (N + 1) E (q + 1) c'.p.ram := (ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega)
    have lev : c'.p.ram 0xCE = y := ce.trans h.level
    have so : (sideOf c.p.ram).toNat = (c.p.ram 0x789).toNat - 1 := by
      unfold sideOf; rw [h.free, ite_eq_left (by decide)]; exact lower_nat _ (Play.mem_allBytes _)
    have zero (z : sideOf c.p.ram = 0) : max 1 (c.p.ram 0x789).toNat = 1 := by
      rw [z] at so; have : (0 : UInt8).toNat = 0 := rfl
      omega
    have top (st' : Cling c'.p.ram) : PoleTop y s c' := ⟨e', al, st.untouched st'.task, up', z7, st', by rw [ce, settled_twice]; exact h.level, kept'⟩
    cases mv with
    | hangs n0 t x st' =>
      refine .inr (.inl ⟨top st', ?_, ph'⟩)
      have : (sideOf c.p.ram).toNat ≠ 0 := fun z => n0 (UInt8.toNat_inj.1 z)
      unfold togo; rw [x, t]; omega
    | over z a b t st' =>
      refine .inr (.inl ⟨top st', ?_, ph'⟩)
      unfold togo; rw [zero z, a, b, t]; decide
    | off z a f =>
      refine .inr (.inr ⟨⟨e', al, st.untouched f.shoved.amb.task, up', z7, f, lev, kept'⟩, ?_, ph'⟩)
      unfold togo; rw [zero z, a]; decide

/-- **From the pole to its foot.** -/
theorem cling_leg (y : UInt8) (s : Ram) (T N E k : Nat) :
    Leg oneOne 1910 (fun q c => (PoleTop y s c ∧ T ≤ togo c.p.ram) ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => PoleFoot y s c ∧ k ≤ count c.p.ram ∧ Phased (N + T) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, PoleTop y s c ∧ T ≤ togo c.p.ram + i ∧ k ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, h.1.1, h.1.2, h.2.1, h.2.2⟩) (fun q c _ ⟨i, h, _, _, ph⟩ => (h.next ph).1) ?_
  rintro q c n c' _ ⟨i, h, l, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', g, ph'⟩ | ⟨h', g, ph'⟩ | ⟨h', g, ph'⟩⟩ := (h.next ph).2 n c' t
  · exact .inl ⟨i, h', by omega, by rw [ct]; exact hk, ph'⟩
  · exact .inl ⟨i + 1, h', by omega, by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩
  · exact .inr ⟨h', by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-! ## Behind the slide -/

theorem edge_shots : ∀ n ∈ edges, (n % 256).toUInt8.toNat = n % 256 ∧ Smb.Bound.SpeedLink.pos16 (n / 256).toUInt8 (n % 256).toUInt8 = n.toUInt16 ∧
    Smb.Bound.SpeedLink.pos16 ((n + 255) / 256).toUInt8 ((n + 255) % 256).toUInt8 = n.toUInt16 + 255 ∧ (0xB7C : UInt16) ≤ n.toUInt16 ∧ (n ≤ 0xC49 → n.toUInt16 ≤ 0xC49) := by native_decide
theorem kept_slid : ∀ a ∈ poleKept, a ∈ slidStays := by native_decide
theorem lowest : ∀ v ∈ allBytes, ∀ w ∈ allBytes, 0x08 ≤ v → 0x9E ≤ w ∨ v.toNat + 61 ≤ w.toNat → 0x45 ≤ w := by native_decide

/-- **The end of the slide**, at any height. `farSky`, the tiles above the floor between the pole's columns and the castle, is asked for at this frame. -/
theorem SlideEnd.top {c : Plan.Core} (h : SlideEnd y s c) (hy : 0x08 ≤ y) (far : Known farSky c.p.ram) : PoleTop (c.p.ram 0xCE) s c ∧ togo c.p.ram = 25 := by
  have on := h.at_.state.on
  obtain ⟨sc, _, z, _, k⟩ := on.here
  have g {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ surfaceShaft.cells sc z [c.p.ram 0xCE]) : c.p.ram a = v := one_of k m
  have x59 : c.p.ram 0x86 = 0x59 := g (by simp [Shaft.cells, surfaceShaft])
  obtain ⟨n, hn, ke, le⟩ := h.swift.edge
  obtain ⟨-, e1, e2, e3, e4⟩ := edge_shots n hn
  have L : (hc c.p.ram).L = n.toUInt16 := by
    simp only [hc, HC.L]; rw [one_of ke (a := 0x71A) (by simp [edgeCells]; rfl), one_of ke (a := 0x71C) (by simp [edgeCells]; rfl)]; exact e1
  have R : (hc c.p.ram).R = n.toUInt16 + 255 := by
    simp only [hc, HC.R]; rw [one_of ke (a := 0x71B) (by simp [edgeCells]; rfl), one_of ke (a := 0x71D) (by simp [edgeCells]; rfl)]; exact e2
  have low : 0x45 ≤ c.p.ram 0xCE := lowest y (Play.mem_allBytes _) _ (Play.mem_allBytes _) hy h.height
  have calm := h.at_.state.calm
  have st : Cling c.p.ram := by
    refine ⟨h.engine, one_of calm (by simp), fun d hd => ?_, ⟨(0x59, 1), by decide, x59, g (by simp [Shaft.cells])⟩, ⟨low, UInt8.le_trans h.low (by decide)⟩, by rw [h.side]; decide,
      by rw [h.run]; exact ⟨by decide, fun _ => UInt8.zero_le⟩, by rw [L, R], by rw [L]; exact ⟨e3, e4 le⟩, h.at_.state.world, fun d hd => ?_⟩
    · simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (refine k _ ?_; simp [Shaft.cells, surfaceShaft])
    · have hd : d ∈ highRows ++ farSky := by unfold clearSky at hd; exact hd
      rcases List.mem_append.1 hd with hd | hd
      · unfold highRows at hd; exact on.map d (List.mem_filter.1 hd).1
      · exact far d hd
  refine ⟨⟨h.at_.entry, h.at_.aligned, h.at_.untouched, h.up, one_of calm (by simp), st, ?_, fun a ha => h.kept a (kept_slid a ha)⟩, ?_⟩
  · have := h.low
    unfold settled; split
    · rfl
    · rename_i n; exact UInt8.le_antisymm (UInt8.not_lt.1 n) this
  · unfold togo; rw [x59, h.side]; decide

/-- **From the end of the slide to the foot of the pole: 25 moves of `$77F`**, from any height at which it can end. -/
theorem slid_leg (y : UInt8) (hy : 0x08 ≤ y) (s : Ram) (N E k : Nat) :
    Leg oneOne 1910 (fun q c => (SlideEnd y s c ∧ Known farSky c.p.ram) ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (∃ v, PoleFoot v s c) ∧ k ≤ count c.p.ram ∧ Phased (N + 25) E q c.p.ram := by
  rintro q c ⟨⟨h, far⟩, h2⟩
  obtain ⟨t, g⟩ := h.top hy far
  exact (cling_leg _ s 25 N E k).mono (fun _ _ h => h) (fun _ _ _ h => ⟨⟨_, h.1⟩, h.2⟩) q c ⟨⟨t, by omega⟩, h2⟩
end

#print axioms cling_leg
#print axioms slid_leg
end Smb.Level.Surface.Home

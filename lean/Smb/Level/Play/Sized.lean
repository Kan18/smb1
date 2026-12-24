import Smb.Level.Play.Walk
import Smb.Level.Play.Lead
import Smb.Level.Size

/-!
# How far his routine takes him while he is changing size

Numbers about `sizeRam`. He does not move, but the screen may still scroll, by the amount `$6FF` left from an earlier
frame, and its edge may carry him along. If that amount is at most 3 (`stale`), his `pace` goes up by at most 3 pixels, a
push out of a wall included, and the screen and the level loader's count go on by the same `u ≤ 3`. True in every level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC)
open Smb.Model.Play
open Smb.Bound.Opening33 (source)

/-- `Steer` without the size. -/
structure Firm (r : Ram) : Prop where
  edge : Stride.edge (hc r) = true
  shown : Stride.shown (hc r) = true
  speed : speedOk (r 0x57) = true
  falls : Falls r

theorem Steer.firm {r : Ram} (s : Steer r) : Firm r := ⟨s.edge, s.shown, s.speed, s.falls⟩

/-- The amount left from an earlier frame is a step of at most 3 pixels either way. -/
def stale (r : Ram) : Prop := r 0x6FF ≤ 3 ∨ 0xFD ≤ r 0x6FF

/-! ## The numbers -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The scroll alone. Compare `stride_c` and `shown_c`. -/
theorem sized_c (a : HC) (lock lr : UInt8) (p : UInt16) (x : a.xs ≤ 3 ∨ 0xFD ≤ a.xs) (e : edge a = true) (s : shown a = true)
    (world : a.L < 0xFF00) :
    let b := scC a lock lr
    (b.spd = a.spd ∨ b.spd = 0) ∧ edge b = true ∧ b.xs = a.xs ∧
    (p = b.P ∨ p = b.P - 1 ∨ p = b.P + 1 → shown (nudge b p) = true) ∧
    (p = b.P ∨ p = b.P - 1 ∨ p = b.P + 1 → q32 (nudge b p) ≤ q32 a + 768) ∧ q32 a ≤ 0x1800000 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.P, HC.D, HC.R, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, q32, nudge, HC.P, HC.L, HC.R, HC.D, pos16]
  bv_decide

theorem stale_c (n w : UInt8) (x : n ≤ 3 ∨ 0xFD ≤ n) (e : w = 0) : (n + w - 1) &&& 0x80 = 0 → n + w ≤ 3 := by
  bv_decide

/-! ## `sizeRam` on these cells -/

theorem sizeRam_eq (r : Ram) : sizeRam r = relApply (scrollApply (ctrl2Apply (xPhysApply (source r)))) := rfl

theorem hc_pre (r : Ram) : hc (ctrl2Apply (xPhysApply (source r))) = hc r := by
  rw [Smb.Bound.SpeedPlay.hc_ctrl2Apply, Smb.Bound.SpeedPlay.hc_xPhysApply, source_hc]

theorem hc_size (r : Ram) : ∃ lock lr, hc (sizeRam r) = scC (hc r) lock lr :=
  ⟨_, _, by rw [sizeRam_eq, Smb.Bound.SpeedPlay.hc_relApply, Smb.Bound.SpeedPlay.hc_scroll, hc_pre]⟩

/-- The cells of the pads and the physics are as before the scroll. -/
theorem size_keep (r : Ram) (i : UInt16) (hi : i ∈ ([0x9F, 0x433, 0x70A, 0x1D, 0x70B] : List UInt16)) :
    sizeRam r i = xPhysApply (source r) i := by
  rw [sizeRam_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold scrollApply
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

theorem size_falls {r : Ram} (d : Dry r) (f : Falls r) : Falls (sizeRam r) :=
  (pre_falls d f).congr fun i hi => size_keep r i (by revert i; decide)

theorem agree_hc {b m : Ram} (ag : AgreeM b m) : hc b = hc m := by
  have g {i : UInt16} (hi : Mcell i = true) : b i = m i := ag i hi
  simp only [hc, g (i := 0x6D) (by decide), g (i := 0x86) (by decide), g (i := 0x400) (by decide), g (i := 0x71A) (by decide),
    g (i := 0x71C) (by decide), g (i := 0x71B) (by decide), g (i := 0x71D) (by decide), g (i := 0x3A1) (by decide), g (i := 0x57) (by decide),
    g (i := 0x6FF) (by decide), g (i := 0x755) (by decide), g (i := 0x785) (by decide), g (i := 0x09) (by decide)]

section
variable {a b c d : Ram}

/-- What the routine leaves of the amount, the speed and the size. -/
theorem sized_keeps (s : Firm a) (st : stale a) (world : (hc a).L < 0xFF00) (ag : AgreeM b (sizeRam a)) :
    b 0x6FF = a 0x6FF ∧ (b 0x57 = a 0x57 ∨ b 0x57 = 0) ∧ b 0x70B = a 0x70B := by
  obtain ⟨lock, lr, hm⟩ := hc_size a
  have k := sized_c (hc a) lock lr 0 st s.edge s.shown world
  simp only at k
  rw [← hm, ← agree_hc ag] at k
  exact ⟨k.2.2.1, k.1, (ag 0x70B (by decide)).trans ((size_keep a _ (by decide)).trans (pre_same a _ (by decide)))⟩

/-- **His routine while he is changing size, and a push out of a wall**, if there is one. `b` is the state behind the
routine, `d` the one behind the push. -/
theorem sized (s : Firm a) (st : stale a) (dry : Dry a) (world : (hc a).L < 0xFF00) (ag : AgreeM b (sizeRam a))
    (bc : colliding.Still b c) (cd : c = d ∨ Push.Pushed c d) :
    Firm d ∧ pace d ≤ pace a + 768 ∧ (d 0x57 = a 0x57 ∨ d 0x57 = 0) ∧ d 0x70B = a 0x70B := by
  obtain ⟨-, b57, b70B⟩ := sized_keeps s st world ag
  have fb : Falls b := (size_falls dry s.falls).congr fun i hi => ag i (by revert i; decide)
  obtain ⟨lock, lr, hm⟩ := hc_size a
  have hb := (agree_hc ag).trans hm
  have bc' := Coast.of_colliding bc
  have cd' : (∀ i, i ∉ Push.pushed → d i = c i) ∧ ((hc d).P = (hc c).P ∨ (hc d).P = (hc c).P - 1 ∨ (hc d).P = (hc c).P + 1) ∧
      (d 0x57 = c 0x57 ∨ d 0x57 = 0) := by
    rcases cd with rfl | p
    · exact ⟨fun _ _ => rfl, .inl rfl, .inl rfl⟩
    · exact ⟨p.1, (push_ways p).1.imp id fun h => h.imp id (·.1), (push_ways p).2⟩
  obtain ⟨same, ways, spd⟩ := cd'
  have eP : (hc c).P = (hc b).P := by
    simp only [hc, HC.P, bc'.1.own 0x6D (by decide), bc'.1.own 0x86 (by decide)]
  rw [eP] at ways
  have keep {i : UInt16} (hi : i ∈ marioCells) (h1 : i ≠ 0x6D) (h2 : i ≠ 0x86) : d i = b i :=
    (same i (by revert i; decide)).trans (bc'.1.own i hi)
  obtain ⟨n1, n2, n3⟩ := nudged (r := b) (r' := d) rfl fun i hi h1 h2 => keep (by revert i; decide) h1 h2
  have k := sized_c (hc a) lock lr (hc d).P st s.edge s.shown world
  simp only at k
  rw [← hb] at k
  obtain ⟨-, k2, -, k4, k5, k6⟩ := k
  have d57 : d 0x57 = a 0x57 ∨ d 0x57 = 0 := by
    rcases spd with e | e
    · rw [e, bc'.2]; exact b57
    · exact .inr e
  refine ⟨⟨n2.trans k2, n3.trans (k4 ways), ?_, ?_⟩, ?_, d57, (keep (by decide) (by decide) (by decide)).trans b70B⟩
  · rcases d57 with e | e <;> rw [e]
    · exact s.speed
    · decide
  · refine falls_loose fb (fun e he => ?_) (keep (by decide) (by decide) (by decide))
    have : d e.1 = c e.1 := same _ (by revert e; decide)
    rw [this]; exact bc'.1.air e he
  · unfold pace
    rw [n1]
    have q := UInt32.le_iff_toNat_le.1 (k5 ways)
    have q6 := UInt32.le_iff_toNat_le.1 k6
    rw [UInt32.toNat_add] at q
    simp at q q6
    omega

/-! ## The screen and the loader -/

set_option maxRecDepth 20000 in
/-- The screen scrolls by `u`, and `u` is added to the count. Compare `move_both`. -/
theorem size_both (s : Firm a) (st : stale a) :
    ∃ u, u ≤ 3 ∧ sizeRam a 0x73D = a 0x73D + u ∧ Scroll.screen (sizeRam a) = (Scroll.screen a + u.toNat) % 65536 := by
  let q := ctrl2Apply (xPhysApply (source a))
  have pre (i : UInt16) (h1 : msW.contains i = false) (h2 : ctrlInApply a i = a i) (h3 : ctrl2Apply (xPhysApply (source a)) i = xPhysApply (source a) i) :
      q i = a i := h3.trans ((msPreApply_keep (ctrlInApply a) i h1).trans h2)
  have q73 : q 0x73D = a 0x73D := pre _ (by decide) (by simp (config := { decide := true }) [ctrlInApply]) rfl
  have q1A : q 0x71A = a 0x71A := pre _ (by decide) (by simp (config := { decide := true }) [ctrlInApply]) rfl
  have q1C : q 0x71C = a 0x71C := pre _ (by decide) (by simp (config := { decide := true }) [ctrlInApply]) rfl
  have m73 : sizeRam a 0x73D = bif Smb.Routine.scrolls q then q 0x73D + Smb.Routine.scrAmt q else q 0x73D := by
    show relApply (scrollApply q) 0x73D = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have m1C : sizeRam a 0x71C = bif Smb.Routine.scrolls q then Smb.Routine.scrLeftX q else q 0x71C := by
    show relApply (scrollApply q) 0x71C = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have m1A : sizeRam a 0x71A = bif Smb.Routine.scrolls q then Smb.Routine.scrLeftPage q else q 0x71A := by
    show relApply (scrollApply q) 0x71A = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have c : (q 0x6FF + q 0x3A1 - 1) &&& 0x80 = 0 → q 0x6FF + q 0x3A1 ≤ 3 := by
    have hq : hc q = hc a := hc_pre a
    have e := s.edge
    simp only [edge, Bool.and_eq_true, beq_iff_eq] at e
    have x : q 0x6FF = a 0x6FF := congrArg HC.xs hq
    have y : q 0x3A1 = 0 := (congrArg HC.plat hq).trans e.2
    exact stale_c _ _ (by rw [x]; exact st) y
  have lt1 := (a 0x71C).toNat_lt
  unfold Scroll.screen
  rw [m73, m1C, m1A, q73, q1A, q1C]
  cases hs : Smb.Routine.scrolls q
  · refine ⟨0, by decide, ?_, ?_⟩
    · simp
    · simp only [Bool.cond_false, UInt8.toNat_zero, Nat.add_zero]
      have := (a 0x71A).toNat_lt
      rw [Nat.mod_eq_of_lt (by omega)]
  · refine ⟨Smb.Routine.scrAmt q, ?_, rfl, ?_⟩
    · simp only [Smb.Routine.scrolls, Smb.Routine.scrPxs, Bool.and_eq_true, beq_iff_eq] at hs
      have c := c hs.2
      simp only [Smb.Routine.scrAmt, Smb.Routine.scrPxs]
      exact amount_le _ _ c
    · simp only [Bool.cond_true, Smb.Routine.scrLeftX, Smb.Routine.scrLeftPage, hs, q1A, q1C]
      exact screen_add _ _ _

/-- The same for the state behind the routine. -/
theorem sized_both (s : Firm a) (st : stale a) (ag : AgreeM b (sizeRam a)) :
    ∃ u, u ≤ 3 ∧ b 0x73D = a 0x73D + u ∧ Scroll.screen b = (Scroll.screen a + u.toNat) % 65536 := by
  obtain ⟨u, hu, h73, hsc⟩ := size_both s st
  refine ⟨u, hu, (ag 0x73D (by decide)).trans h73, ?_⟩
  rw [← hsc]
  unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]

/-- The loader's count goes on by at most 3. -/
theorem Behind.sized {fin : UInt8} {n : Nat} (p : Behind fin n a) (s : Firm a) (st : stale a) (ag : AgreeM b (sizeRam a))
    (same : ∀ i, i < 0x800 → inRanges moveRanges i = false → b i = a i) : Behind fin (n + 3) b := by
  obtain ⟨p1, p2⟩ := p
  have o {i : UInt16} (l : i < 0x800) (hi : inRanges moveRanges i = false) := same i l hi
  obtain ⟨u, hu, hd, -⟩ := sized_both s st ag
  refine ⟨by rw [o (by decide) (by decide)]; exact p1, ?_⟩
  unfold ahead rest column at p2 ⊢
  rw [o (i := 0x71F) (by decide) (by decide), o (i := 0x725) (by decide) (by decide), o (i := 0x726) (by decide) (by decide), hd, UInt8.toNat_add]
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  have := Nat.mod_le ((a 0x73D).toNat + u.toNat) (2 ^ 8)
  omega

/-- The loader stays within `k` of the screen. -/
theorem Lead.sized {k : Nat} (p : Lead k a) (s : Firm a) (st : stale a) (ag : AgreeM b (sizeRam a))
    (same : ∀ i, i < 0x800 → inRanges moveRanges i = false → b i = a i) (hs : Scroll.screen a + 3 < 65536) : Lead k b := by
  obtain ⟨u, hu, h73, hsc⟩ := sized_both s st ag
  refine p.both hu hs h73 hsc fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> exact same _ (by decide) (by decide)

/-- The screen does not go left, and goes right by at most 3. -/
theorem screen_sized (s : Firm a) (st : stale a) (ag : AgreeM b (sizeRam a)) (hs : Scroll.screen a + 3 < 65536) :
    Scroll.screen a ≤ Scroll.screen b ∧ Scroll.screen b ≤ Scroll.screen a + 3 := by
  obtain ⟨u, hu, _, hsc⟩ := sized_both s st ag
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  rw [hsc, Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms sized_keeps
#print axioms sized
#print axioms size_both
#print axioms Behind.sized
#print axioms Lead.sized
#print axioms screen_sized
end

end Smb.Level.Play

import Smb.Level.Surface.ArcTable
import Smb.Level.Surface.PoleGround

/-!
# His routine, for his height and his speed upwards: he stands, jumps, or is one frame further in the air
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Skies

variable {r s q : Ram}

theorem signed_up {w : UInt16} (h : 0x8000 ≤ w) : signed w = (w.toNat : Int) - 65536 := ite_eq_right fun k => u16_absurd k h
theorem signed_dn {w : UInt16} (h : w < 0x8000) : signed w = (w.toNat : Int) := ite_eq_left h
theorem signed_neg {w : UInt16} : signed w < 0 ↔ 0x8000 ≤ w := by
  rcases u16_split w 0x8000 with h | h
  · rw [signed_dn h]; exact ⟨fun k => by omega, fun k => (u16_absurd h k).elim⟩
  · rw [signed_up h]; exact ⟨fun _ => h, fun _ => by have := w.toNat_lt; omega⟩

/-- On the screen. -/
theorem drop_one (h : r 0xB5 = 1) : drop r = ((cat (r 0xCE) (r 0x416)).toNat : Int) := by
  have e := tall_cat (c := r 0xCE) (m := r 0x416) h
  have k := (cat (r 0xCE) (r 0x416)).toNat_lt
  unfold drop tall
  rw [e, UInt32.toNat_add, UInt16.toNat_toUInt32, show (0x810000 : UInt32).toNat = 0x810000 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega
theorem cat_nat (a b : UInt8) : (cat a b).toNat = 256 * a.toNat + b.toNat := by
  have e : cat a b = a.toUInt16 * 256 + b.toUInt16 := by unfold cat; bv_decide
  have := a.toNat_lt; have := b.toNat_lt
  rw [e, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, show (256 : UInt16).toNat = 256 from by decide]
  omega
theorem drop_ce (h : r 0xB5 = 1) : drop r = 256 * ((r 0xCE).toNat : Int) + (r 0x416).toNat := by rw [drop_one h, cat_nat]; omega

/-- **One run of his routine.** -/
inductive Rise (s q : Ram) : Prop
  | stand (was : s 0x1D = 0) (t : drop q = drop s) (w : fast q = 0) (d : q 0x70A = s 0x70A)
  /-- `quick` is the jump with a run-up; the least that each of them does. -/
  | jump (was : s 0x1D = 0) (d : 0x60 ≤ (q 0x70A).toNat)
      (how : 0x1000 ≤ drop s → (drop s - 1280 - 255 ≤ drop q) ∧ (0x3000 ≤ drop s →
        (0x3000 - 1280 ≤ drop q ∧ -1280 + 0x28 ≤ fast q ∧ 0x28 ≤ (q 0x709).toNat ∧ 0x90 ≤ (q 0x70A).toNat) ∨
          (0x3000 - 1024 ≤ drop q ∧ -1024 + 0x1E ≤ fast q ∧ 0x1E ≤ (q 0x709).toNat ∧ 0x60 ≤ (q 0x70A).toNat)))
  | fly (was : s 0x1D ≠ 0) (f : Flight s q)

/-! ## In the air -/

private theorem grav_dn (g : UInt8) (w : UInt16) (h : w < 0x600) :
    Smb.Routine.gravityVel 0 g 0 4 w < 0x8000 ∧ (w + g.toUInt16 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∨ 0x400 ≤ Smb.Routine.gravityVel 0 g 0 4 w) ∧ w + g.toUInt16 < 0x8000 := by
  unfold Smb.Routine.gravityVel; bv_decide
private theorem grav_up (g : UInt8) (w : UInt16) (h : 0xFB00 ≤ w) :
    (w + g.toUInt16 < 0x8000 ∧ Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16) ∨ (0xFB00 ≤ w + g.toUInt16 ∧ Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16) := by
  unfold Smb.Routine.gravityVel; bv_decide

theorem grav_signed (g : UInt8) (w : UInt16) (h : w < 0x600 ∨ 0xFB00 ≤ w) : min 1024 (signed w + g.toNat) ≤ signed (Smb.Routine.gravityVel 0 g 0 4 w) := by
  have gl := g.toNat_lt
  have wl := w.toNat_lt
  have e : (w + g.toUInt16).toNat = (w.toNat + g.toNat) % 65536 := by rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
  rcases h with h | h
  · obtain ⟨a, b, c⟩ := grav_dn g w h
    have h' := UInt16.lt_iff_toNat_lt.1 h
    rw [show (0x600 : UInt16).toNat = 0x600 from rfl] at h'
    rw [signed_dn a, signed_dn (UInt16.lt_trans h (by decide))]
    rcases b with b | b
    · have b := UInt16.le_iff_toNat_le.1 b
      omega
    · have b := UInt16.le_iff_toNat_le.1 b
      rw [show (0x400 : UInt16).toNat = 0x400 from rfl] at b
      omega
  · have h' := UInt16.le_iff_toNat_le.1 h
    rw [show (0xFB00 : UInt16).toNat = 0xFB00 from rfl] at h'
    rw [signed_up (UInt16.le_trans (by decide) h)]
    rcases grav_up g w h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b, signed_dn a, e]
      have a' := UInt16.lt_iff_toNat_lt.1 a
      rw [e, show (0x8000 : UInt16).toNat = 0x8000 from rfl] at a'
      omega
    · rw [b, signed_up (UInt16.le_trans (by decide) a), e]
      have a' := UInt16.le_iff_toNat_le.1 a
      rw [e, show (0xFB00 : UInt16).toNat = 0xFB00 from rfl] at a'
      omega

private theorem leap_kind (h : UInt16) (xa : UInt8) (low : 0x1000 ≤ h) :
    (airMove (leap h xa) false).p ≤ 0xFB00 ∧
    ((h &&& 0xFF00 = (airMove (leap h xa) false).p + 1280 ∧ 0xFB28 ≤ (airMove (leap h xa) false).w ∧ 0x28 ≤ (airMove (leap h xa) false).g ∧ 0x90 ≤ (airMove (leap h xa) false).d) ∨
      (h &&& 0xFF00 = (airMove (leap h xa) false).p + 1024 ∧ 0xFC1E ≤ (airMove (leap h xa) false).w ∧ 0x1E ≤ (airMove (leap h xa) false).g ∧ 0x60 ≤ (airMove (leap h xa) false).d)) := by
  simp only [airMove, leap, cat, jumpClass, tbl7, Smb.Routine.gravityVel, Bool.false_eq_true, ite_false]
  bv_decide
private theorem and_ff (h : UInt16) : h ≤ (h &&& 0xFF00) + 255 ∧ (h &&& 0xFF00) ≤ h ∧ (0x3000 ≤ h → 0x3000 ≤ h &&& 0xFF00) := by refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem on_screen {h c m h' c' m' : UInt8} (k : h = 1) (l : 0x1000 ≤ cat c m) (g : cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' = 1 := by
  unfold Near24 high24 at n; unfold cat at l g; bv_decide

/-- **His routine.** `ground`: he stands on the screen, not in the floor. -/
theorem rise (d : Dry s) (e8 : s 0x0E = 8) (f : Fall.Falls s) (K : High s) (page : s 0xB5 ≤ 1) (row : s 0x1D = 0 → (airOf s).w = 0)
    (ground : s 0x1D = 0 → (airOf s).p < 0xB100) : Rise s (moveRam s) := by
  have n : s 0x0E ≠ 0x0B := by rw [e8]; decide
  have v := vok_byte f.speed
  have pg := page_tall (c := s 0xCE) (m := s 0x416) page
  obtain ⟨g1, g2⟩ := tall_goes d n f.state
  rcases Falling.air_goes d n f.state with ⟨r0, m0, a⟩ | ⟨r0, m1, a⟩ | ⟨r0, m, a⟩
  · obtain ⟨_, t⟩ := g1 r0 (by rw [m0]; decide)
    refine .stand r0 (by unfold drop; rw [t]) ?_ (congrArg AirS.d a)
    show signed (airOf (moveRam s)).w = 0
    rw [a, row r0]; rfl
  · have one : s 0xB5 = 1 := by have := K.stands r0; revert this page; generalize s 0xB5 = u; intro a b; bv_decide
    have near := tall_move d e8 f.state v (by exact UInt32.le_trans (by decide) pg.1) (by exact UInt32.le_trans pg.2 (by decide))
    have p60 : 0x60 ≤ (moveRam s 0x70A).toNat := by
      have k : (0x60 : UInt8) ≤ (airMove (leap (airOf s).p (s 0x700)) false).d := by
        simp only [airMove, leap, jumpClass, tbl7, Bool.false_eq_true, ite_false]; bv_decide
      rw [← a] at k; exact UInt8.le_iff_toNat_le.1 k
    refine .jump r0 p60 fun lo => ?_
    rw [drop_one one] at lo ⊢
    have pN : (airOf s).p = cat (s 0xCE) (s 0x416) := rfl
    have lo' : 0x1000 ≤ cat (s 0xCE) (s 0x416) := UInt16.le_iff_toNat_le.2 (by show 0x1000 ≤ _; omega)
    have one' : moveRam s 0xB5 = 1 := on_screen one lo' (ground r0) near
    obtain ⟨k0, k⟩ := leap_kind (airOf s).p (s 0x700) (by rw [pN]; exact lo')
    obtain ⟨a1, a2, a3⟩ := and_ff (airOf s).p
    rw [← a] at k k0
    rw [drop_one one']
    have qp : (airOf (moveRam s)).p = cat (moveRam s 0xCE) (moveRam s 0x416) := rfl
    have qw : fast (moveRam s) = signed (airOf (moveRam s)).w := rfl
    rw [← pN, ← qp, qw]
    have k0 := UInt16.le_iff_toNat_le.1 k0
    rw [show (0xFB00 : UInt16).toNat = 0xFB00 from rfl] at k0
    have a1 := UInt16.le_iff_toNat_le.1 a1
    have a2 := UInt16.le_iff_toNat_le.1 a2
    have pl := (airOf s).p.toNat_lt
    have al : ((airOf s).p &&& 0xFF00).toNat ≤ 65280 := by
      have : (airOf s).p &&& 0xFF00 ≤ 0xFF00 := by bv_decide
      exact UInt16.le_iff_toNat_le.1 this
    rw [UInt16.toNat_add, show (255 : UInt16).toNat = 255 from rfl, Nat.mod_eq_of_lt (by omega)] at a1
    have hi : 0x3000 ≤ (airOf s).p.toNat → 0x3000 ≤ ((airOf s).p &&& 0xFF00).toNat := fun h => UInt16.le_iff_toNat_le.1 (a3 (UInt16.le_iff_toNat_le.2 h))
    rcases k with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · have b1 := congrArg UInt16.toNat b1
      rw [UInt16.toNat_add, show (1280 : UInt16).toNat = 1280 from rfl] at b1
      have b2' := UInt16.le_iff_toNat_le.1 b2
      rw [show (0xFB28 : UInt16).toNat = 0xFB28 from rfl] at b2'
      refine ⟨by omega, fun h => .inl ⟨by have := hi (by omega); omega, ?_, UInt8.le_iff_toNat_le.1 b3, UInt8.le_iff_toNat_le.1 b4⟩⟩
      rw [signed_up (UInt16.le_trans (by decide) b2)]; omega
    · have b1 := congrArg UInt16.toNat b1
      rw [UInt16.toNat_add, show (1024 : UInt16).toNat = 1024 from rfl] at b1
      have b2' := UInt16.le_iff_toNat_le.1 b2
      rw [show (0xFC1E : UInt16).toNat = 0xFC1E from rfl] at b2'
      refine ⟨by omega, fun h => .inr ⟨by have := hi (by omega); omega, ?_, UInt8.le_iff_toNat_le.1 b3, UInt8.le_iff_toNat_le.1 b4⟩⟩
      rw [signed_up (UInt16.le_trans (by decide) b2)]; omega
  · have t := g2 r0
    refine .fly r0 ?_
    have hw : (airOf s).w < 0x600 ∨ 0xFB00 ≤ (airOf s).w := by
      rcases K.speed with u | u
      · right; show _ ≤ cat _ _; rw [cat_fb]; exact u
      · left; exact cat_6 _ _ (v.resolve_left (by revert u; generalize s 0x9F = x; intro u; bv_decide))
    have ht : drop (moveRam s) = drop s + fast s := by
      unfold drop fast
      rw [t]
      rcases K.speed with u | u
      · have e := fell_up (h := s 0xB5) (c := s 0xCE) (m := s 0x416) (f := s 0x433) (fb_80 u).1 pg.2 (UInt32.le_trans (by decide) pg.1)
        have hu : 0xFB00 ≤ cat (s 0x9F) (s 0x433) := by rw [cat_fb]; exact u
        rw [signed_up (UInt16.le_trans (by decide) hu)]
        have := (cat (s 0x9F) (s 0x433)).toNat_lt
        unfold tall; omega
      · have v5 : s 0x9F ≤ 5 := v.resolve_left (by revert u; generalize s 0x9F = x; intro u; bv_decide)
        have e := fell_down (h := s 0xB5) (c := s 0xCE) (m := s 0x416) (f := s 0x433) v5 pg.2
        rw [signed_dn (UInt16.lt_trans (cat_6 _ _ v5) (by decide))]
        unfold tall; omega
    unfold airWays at a
    obtain ⟨b, hb, a⟩ := List.mem_map.1 a
    have eg : moveRam s 0x709 = if b = true then s 0x70A else s 0x709 := (congrArg AirS.g a).symm
    refine ⟨ht, ?_, (congrArg AirS.d a).symm, ?_⟩
    · have ew : fast (moveRam s) = signed (Smb.Routine.gravityVel 0 (if b = true then s 0x70A else s 0x709) 0 4 (airOf s).w) := by
        show signed (airOf (moveRam s)).w = _; rw [← a]; rfl
      rw [ew, eg]; exact grav_signed _ _ hw
    · cases b
      · refine .inl ⟨eg, signed_neg.2 ?_⟩
        rcases u16_split (airOf s).w 0x8000 with k | k
        · rw [ite_eq_left k] at hb; exact absurd (List.mem_singleton.1 hb) (by decide)
        · exact k
      · exact .inr eg

#print axioms rise
end Smb.Level.Surface.Arcs

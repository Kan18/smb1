import Smb.Level.Surface.PoleFront

/-!
# A fall from high enough goes through the base block's row in 3 frames

`Strong` says "high enough" with one number for height and speed: with fall force `d`, height `p` and speed `w`, `(2w - d)² - 8d(p - top d)` stays the same in a frame with that force, and in a rise
with a smaller one it only grows (but for the frame in which he turns, which the bound for a rise makes up for). So `Strong` is closed under his routine, whatever the pad does (`Strong.move`).

* It holds behind the first movement of every jump from the floor or a row above it (`Strong.leap`), and for everything at `$97` or higher up (`Strong.high`), a slip off a ledge of row `$90` among it.
  So there is no bound from above.
* `few`: at most 3 frames in the row. `Strong.few` gives it.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-! ## The number -/

/-- The gravities of the three jumps: now, and in a fall. -/
def pulls : List (UInt8 × UInt8) := [(0x20, 0x70), (0x70, 0x70), (0x1E, 0x60), (0x60, 0x60), (0x28, 0x90), (0x90, 0x90)]

/-- The height from which on every fall is `Strong`. -/
def top (d : Int) : Int := if d = 0x70 then 0x9A00 else 0x9700

/-- `(2w - d)² - 8d(p - top d)`. -/
def might (p w d : Int) : Int := (2 * w - d) * (2 * w - d) - 8 * d * (p - top d)

/-- The speed with its sign. -/
def sw (w : UInt16) : Int := if w < 0x8000 then w.toNat else (w.toNat : Int) - 65536

structure Strong (a : AirS) : Prop where
  pull : (a.g, a.d) ∈ pulls
  /-- Falling. -/
  down : a.w < 0x8000 → 0x400 ≤ a.w ∨ 0 ≤ might a.p.toNat (sw a.w) a.d.toNat
  /-- Rising: something more, for the frame in which he turns. -/
  up : 0x8000 ≤ a.w → (a.d.toNat : Int) * a.d.toNat ≤ might a.p.toNat (sw a.w) a.d.toNat

theorem sw_dn {w : UInt16} (h : w < 0x8000) : sw w = w.toNat ∧ w.toNat < 32768 := ⟨ite_eq_left h, UInt16.lt_iff_toNat_lt.1 h⟩
theorem sw_up {w : UInt16} (h : 0x8000 ≤ w) : sw w = (w.toNat : Int) - 65536 ∧ 32768 ≤ w.toNat ∧ w.toNat < 65536 :=
  ⟨ite_eq_right (u16_up h), UInt16.le_iff_toNat_le.1 h, w.toNat_lt⟩

theorem sq_step (w g d : Int) : (2 * (w + g) - d) * (2 * (w + g) - d) = (2 * w - d) * (2 * w - d) + 4 * (g * (2 * w - d)) + 4 * (g * g) := by
  have e : 2 * (w + g) - d = (2 * w - d) + 2 * g := by omega
  rw [e]
  generalize 2 * w - d = u
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u (2 * g), Int.mul_assoc 2 g u, Int.mul_assoc 2 g (2 * g), Int.mul_left_comm g 2 g]
  omega

/-- **A frame with force `g`** where a fall has `d`: with `g = d` the number stays, and in a rise a smaller `g` only adds to it. -/
theorem might_step {g d : UInt8} (h : (g, d) ∈ pulls) (p w : Int) :
    (g = d → might (p + w) (w + g.toNat) d.toNat = might p w d.toNat) ∧
    (w < 0 → (d.toNat : Int) * d.toNat ≤ might p w d.toNat → 0 ≤ might (p + w) (w + g.toNat) d.toNat ∧
      (w + g.toNat < 0 → (d.toNat : Int) * d.toNat ≤ might (p + w) (w + g.toNat) d.toNat)) := by
  unfold pulls at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  unfold might
  rw [sq_step]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [show UInt8.toNat 0x20 = 32 from rfl, show UInt8.toNat 0x70 = 112 from rfl, show UInt8.toNat 0x1E = 30 from rfl, show UInt8.toNat 0x60 = 96 from rfl,
      show UInt8.toNat 0x28 = 40 from rfl, show UInt8.toNat 0x90 = 144 from rfl, Int.cast_ofNat_Int]
    generalize (2 * w - _) * (2 * w - _) = q
    generalize top _ = t
    refine ⟨fun e => ?_, fun a b => ⟨?_, fun c => ?_⟩⟩
    · first
        | exact absurd e (by decide)
        | omega
    all_goals omega

/-! ## His routine -/

theorem vel_dn {w : UInt16} {g : UInt8} (h : w < 0x7000) :
    Smb.Routine.gravityVel 0 g 0 4 w < 0x8000 ∧ (0x400 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∨ w < 0x400 ∧ Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16) := by
  unfold Smb.Routine.gravityVel; constructor <;> bv_decide
theorem vel_up {w : UInt16} {g : UInt8} (h : 0x8000 ≤ w) : Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16 := by
  unfold Smb.Routine.gravityVel; bv_decide

theorem sw_add {w : UInt16} {g : UInt8} (h : w < 0x400 ∨ 0x8000 ≤ w) : sw (w + g.toUInt16) = sw w + g.toNat := by
  have g8 := g.toNat_lt
  have e : (w + g.toUInt16).toNat = (w.toNat + g.toNat) % 65536 := by rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
  rcases h with h | h
  · have a := UInt16.lt_iff_toNat_lt.1 h
    rw [show (0x400 : UInt16).toNat = 1024 from rfl] at a
    have k : (w + g.toUInt16).toNat = w.toNat + g.toNat := by rw [e, Nat.mod_eq_of_lt (by omega)]
    rw [(sw_dn (UInt16.lt_iff_toNat_lt.2 (by rw [k]; show _ < 32768; omega))).1, (sw_dn (UInt16.lt_iff_toNat_lt.2 (by show _ < 32768; omega))).1, k]; omega
  · obtain ⟨s, a, b⟩ := sw_up h
    rw [s]
    by_cases c : w.toNat + g.toNat < 65536
    · have k : (w + g.toUInt16).toNat = w.toNat + g.toNat := by rw [e, Nat.mod_eq_of_lt c]
      rw [(sw_up (UInt16.le_iff_toNat_le.2 (by rw [k]; show 32768 ≤ _; omega))).1, k]; omega
    · have k : (w + g.toUInt16).toNat = w.toNat + g.toNat - 65536 := by rw [e, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [(sw_dn (UInt16.lt_iff_toNat_lt.2 (by rw [k]; show _ < 32768; omega))).1, k]; omega

/-- The height, on the page. -/
theorem p_add {a : AirS} (hi : airHigh a = true) : ((a.p + a.w).toNat : Int) = a.p.toNat + sw a.w := by
  have p := a.p.toNat_lt
  have e := UInt16.toNat_add a.p a.w
  unfold airHigh at hi
  by_cases d : a.w < 0x8000
  · rw [ite_eq_left d] at hi
    have k := UInt16.le_iff_toNat_le.1 (of_decide_eq_true hi)
    obtain ⟨s, l⟩ := sw_dn d
    rw [s]; omega
  · rw [ite_eq_right d] at hi
    have k := UInt16.le_iff_toNat_le.1 (of_decide_eq_true hi)
    obtain ⟨s, l, l'⟩ := sw_up (u16_dn d)
    rw [s]; omega

theorem pulls_fall {g d : UInt8} (h : (g, d) ∈ pulls) : (d, d) ∈ pulls := by
  unfold pulls at *
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

/-- **His routine keeps `Strong`**, for every pad. -/
theorem Strong.move {a b : AirS} (s : Strong a) (hi : airHigh a = true) (slow : a.w < 0x8000 → a.w < 0x7000) (h : b ∈ airWays a) : Strong b := by
  unfold airWays at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  have fall : a.w < 0x8000 → f = true := fun w => by rw [ite_eq_left w] at hf; exact List.mem_singleton.1 hf
  have pull : ((airMove a f).g, a.d) ∈ pulls := by cases f; exact s.pull; exact pulls_fall s.pull
  have pe : ((airMove a f).p.toNat : Int) = a.p.toNat + sw a.w := p_add hi
  have we : (airMove a f).w = Smb.Routine.gravityVel 0 (airMove a f).g 0 4 a.w := by cases f <;> rfl
  have de : (airMove a f).d = a.d := rfl
  have step := might_step pull a.p.toNat (sw a.w)
  by_cases d : a.w < 0x8000
  · have ge : (airMove a f).g = a.d := by rw [fall d]; rfl
    obtain ⟨n, v⟩ := vel_dn (g := (airMove a f).g) (slow d)
    rw [← we] at n v
    refine ⟨pull, fun _ => v.imp_right fun ⟨l, e⟩ => ?_, fun u => (u16_up u n).elim⟩
    rw [pe, de, e, sw_add (.inl l), step.1 ge]
    exact (s.down d).resolve_left fun k => u16_absurd l k
  · have u := u16_dn d
    have e := vel_up (g := (airMove a f).g) u
    rw [← we] at e
    have neg : sw a.w < 0 := by obtain ⟨x, _, y⟩ := sw_up u; omega
    have k := step.2 neg (s.up u)
    rw [← sw_add (.inr u), ← e, ← pe] at k
    exact ⟨pull, fun _ => .inr k.1, fun z => k.2 (by obtain ⟨x, _, y⟩ := sw_up z; omega)⟩

/-! ## Where it begins -/

theorem self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- **From `top` on up every fall is `Strong`**, and every rise too: there is no bound from above. -/
theorem Strong.high {a : AirS} (g : (a.g, a.d) ∈ pulls) (h : a.p ≤ 0x9700) : Strong a := by
  have p := UInt16.le_iff_toNat_le.1 h
  rw [show (0x9700 : UInt16).toNat = 38656 from rfl] at p
  have key (w : Int) : (2 * w - a.d.toNat) * (2 * w - a.d.toNat) ≤ might a.p.toNat w a.d.toNat := by
    unfold might
    generalize (2 * w - _) * (2 * w - _) = q
    have g := g
    unfold pulls at g
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at g
    rcases g with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
    · simp only [show UInt8.toNat 0x70 = 112 from rfl, show UInt8.toNat 0x60 = 96 from rfl, show UInt8.toNat 0x90 = 144 from rfl, Int.cast_ofNat_Int, top]
      simp only [show ((96 : Int) = 0x70) = False from by simp, show ((144 : Int) = 0x70) = False from by simp, ite_true, ite_false]
      omega
  refine ⟨g, fun _ => .inr (Int.le_trans (self_nonneg _) (key _)), fun u => Int.le_trans ?_ (key _)⟩
  obtain ⟨s, l, l'⟩ := sw_up u
  generalize sw a.w = w at *
  have d0 : (0 : Int) ≤ a.d.toNat := Int.natCast_nonneg _
  generalize (a.d.toNat : Int) = d at *
  have e : (2 * w - d) * (2 * w - d) = (d - 2 * w) * (d - 2 * w) := by rw [← Int.neg_mul_neg]; congr 1 <;> omega
  rw [e]
  exact Int.mul_le_mul (by omega) (by omega) d0 (by omega)

instance (a : AirS) : Decidable (Strong a) :=
  decidable_of_iff ((a.g, a.d) ∈ pulls ∧ (a.w < 0x8000 → 0x400 ≤ a.w ∨ 0 ≤ might a.p.toNat (sw a.w) a.d.toNat) ∧
      (0x8000 ≤ a.w → (a.d.toNat : Int) * a.d.toNat ≤ might a.p.toNat (sw a.w) a.d.toNat)) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.pull, h.down, h.up⟩⟩

theorem leap_table : ∀ n : Nat, n < 12 → ∀ x : Nat, x < 256 → n ≠ 0 →
    Strong (airMove (leap (n.toUInt16 * 0x1000) x.toUInt8) false) ∧ (n < 11 → Strong (leap (n.toUInt16 * 0x1000) x.toUInt8)) := by native_decide

theorem row_no {p : UInt16} (r : p &&& 0xF00 = 0) (h : p < 0xB100) : p >>> 12 < 12 ∧ p &&& (0xFF00 : UInt16) = (p >>> 12) * (0x1000 : UInt16) ∧ (0x500 ≤ p → p >>> 12 ≠ 0) ∧ (p < 0xB000 → p >>> 12 < 11) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
theorem leap_row (p : UInt16) (xa : UInt8) : leap p xa = leap (p &&& 0xFF00) xa := by
  unfold leap; rw [show p &&& 0xFF00 &&& 0xFF00 = p &&& 0xFF00 from by bv_decide]

/-- **Every jump**, from its first movement; from above the floor (`$A0` or higher) also one that has not moved him yet. -/
theorem Strong.leap {p : UInt16} (r : p &&& 0xF00 = 0) (lo : 0x500 ≤ p) (h : p < 0xB100) (xa : UInt8) :
    Strong (airMove (leap p xa) false) ∧ (p < 0xB000 → Strong (Surface.leap p xa)) := by
  obtain ⟨a, b, c, d⟩ := row_no r h
  have n0 : (p >>> 12).toNat ≠ 0 := fun e => c lo (UInt16.toNat_inj.1 e)
  have := leap_table (p >>> 12).toNat (UInt16.lt_iff_toNat_lt.1 a) xa.toNat xa.toNat_lt n0
  rw [show (p >>> 12).toNat.toUInt16 = p >>> 12 from UInt16.ofNat_toNat, show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat, ← b, ← leap_row] at this
  exact ⟨this.1, fun k => this.2 (UInt16.lt_iff_toNat_lt.1 (d k))⟩

/-! ## The frames in the block's row -/

def quickB : Nat → AirS → Bool
  | 0, a => 0xB000 ≤ (airMove a true).p
  | n + 1, a => 0xB000 ≤ (airMove a true).p || quickB n (airMove a true)
theorem quickB_ok : ∀ {n : Nat} {a : AirS}, quickB n a = true → quick n a
  | 0, _, h => by unfold quickB at h; unfold quick; exact of_decide_eq_true h
  | _ + 1, _, h => (Bool.or_eq_true_iff.1 h).elim (fun k => .inl (of_decide_eq_true k)) fun k => .inr (quickB_ok k)

/-- At most 3 frames in the row. -/
def few (a : AirS) : Bool := if a.p < 0xA500 then (airMove a true).p < 0xA500 || quickB 3 a else 0xB000 ≤ a.p || quickB 2 a

/-- The present gravity does not matter in a fall. -/
def plain (a : AirS) : AirS := { a with g := a.d }
theorem few_plain (a : AirS) : few (plain a) = few a := rfl

theorem strong_table : ∀ d ∈ ([0x70, 0x60, 0x90] : List UInt8), ∀ p : Nat, p < 4096 → ∀ w : Nat, w < 1024 →
    (0 ≤ might ((p.toUInt16 + 0xA000).toNat : Int) (w : Int) d.toNat → few ⟨p.toUInt16 + 0xA000, w.toUInt16, d, d⟩ = true) := by native_decide

theorem few_high {a : AirS} (h : a.p < 0xA000) (w : a.w < 0x500) : few a = true := by
  unfold few airMove
  have : a.p + a.w < 0xA500 := by generalize a.p = p at *; generalize a.w = w at *; bv_decide
  have q : a.p < 0xA500 := by generalize a.p = p at *; bv_decide
  simp [this, q]

theorem few_fast {a : AirS} (lo : 0xA000 ≤ a.p) (w : 0x400 ≤ a.w) (hi : a.w < 0x1500) : few a = true := by
  obtain ⟨p, w, g, d⟩ := a
  simp only [few, quickB, airMove, ite_true, Smb.Routine.gravityVel] at *
  bv_decide

theorem pulls_d {g d : UInt8} (h : (g, d) ∈ pulls) : d ∈ ([0x70, 0x60, 0x90] : List UInt8) := by
  unfold pulls at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

theorem u16_up' {w : UInt16} (h : w < 0x8000) : ¬ 0x8000 ≤ w := by bv_decide

/-- How fast a `Fair` fall is. -/
theorem _root_.Smb.Level.Surface.Fair.below {a : AirS} (f : Fair a) (dn : a.w < 0x8000) : a.w < 0x1500 := by
  have := f.short dn
  cases f with
  | slow _ _ w => generalize a.w = w at *; bv_decide
  | fast k =>
    have := (fast_facts k).2.1.resolve_left (u16_up' dn)
    have e : (inRow a).p + (inRow a).w = (a.p &&& 0xFFF) + a.w := rfl
    generalize a.w = w at *; generalize a.p = p at *; bv_decide

/-- **`Strong` falls through the row in 3 frames.** -/
theorem Strong.few {a : AirS} (s : Strong a) (f : Fair a) (dn : a.w < 0x8000) (deep : a.p < 0xB000) (row : 0xA000 ≤ a.p) : few a = true := by
  rcases u16_split a.w 0x400 with w | w
  · have k := (s.down dn).resolve_left fun k => u16_absurd w k
    have pe : (a.p - 0xA000).toNat.toUInt16 + 0xA000 = a.p := by rw [show (a.p - 0xA000).toNat.toUInt16 = a.p - 0xA000 from UInt16.ofNat_toNat]; bv_decide
    have pl : a.p - 0xA000 < 4096 := by bv_decide
    have := strong_table a.d (pulls_d s.pull) (a.p - 0xA000).toNat (UInt16.lt_iff_toNat_lt.1 pl) a.w.toNat (UInt16.lt_iff_toNat_lt.1 w)
    rw [pe, show a.w.toNat.toUInt16 = a.w from UInt16.ofNat_toNat, ← (sw_dn dn).1] at this
    exact this k
  · exact few_fast row w (f.below dn)

#print axioms Strong.move
#print axioms Strong.few
end Smb.Level.Surface.FrontOf

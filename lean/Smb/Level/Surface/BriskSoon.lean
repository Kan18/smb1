import Smb.Level.Surface.BriskStep

/-!
# Low down with little speed he is soon on the floor

`soon_low`: with `$CE` from `$97` to `$AF` and a speed of at most 2 pixels up or down (behind a bump, behind a brick, behind a slip) he is on the floor within 40 movements, whatever the pad does: at
2.5 pixels a movement that is 100 pixels. The bound is a trajectory from below, with the smallest force of a rise (`$1E`) and of a fall (`$60`).

`flies`: his routine and a collision that leaves his height and speed alone keep `Way`. It asks less than `Comes.next`: nothing of the pole's block but where he stands.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- From below: the height is at least `p`, the speed at least `w`. -/
def lands : Nat → Int → Int → Bool
  | 0, _, _ => false
  | n + 1, p, w => 0 ≤ p + w && (0xB000 ≤ p + w || lands n (p + w) (if w < 0 then w + 30 else min (w + 96) 1024))

theorem pulls_least {g d : UInt8} (h : (g, d) ∈ pulls) : 30 ≤ g.toNat ∧ g.toNat ≤ 144 ∧ 96 ≤ d.toNat ∧ d.toNat ≤ 144 := by
  unfold pulls at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem pulls_seven {g d : UInt8} (h : (g, d) ∈ pulls) : g ≤ 0x70 ∨ g = 0x90 := by
  unfold pulls at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- A fall no faster than his routine makes it. -/
def Calm (a : AirS) : Prop := 0x8000 ≤ a.w ∨ a.w < 0x480 ∨ 0x500 ≤ a.w ∧ a.w < 0x510 ∧ a.d = 0x90

theorem vel_low {w : UInt16} {g : UInt8} (h : w < 0x480 ∨ 0x500 ≤ w ∧ w < 0x510 ∧ g = 0x90) (k : g ≤ 0x70 ∨ g = 0x90) :
    (Smb.Routine.gravityVel 0 g 0 4 w < 0x480 ∨ 0x500 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∧ Smb.Routine.gravityVel 0 g 0 4 w < 0x510 ∧ g = 0x90) ∧
    (0x400 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∨ w < 0x400 ∧ Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16) := by
  unfold Smb.Routine.gravityVel; constructor <;> bv_decide
theorem calm_most {w : UInt16} {g : UInt8} (h : w < 0x480 ∨ 0x500 ≤ w ∧ w < 0x510 ∧ g = 0x90) : w < 0x510 := by bv_decide

/-- One movement, in numbers. -/
theorem low_move {a b : AirS} (h : b ∈ airWays a) (pull : (a.g, a.d) ∈ pulls) (hi : a.p < 0xB000) (w : Calm a) (up : 0 ≤ (a.p.toNat : Int) + sw a.w) :
    (b.p.toNat : Int) = a.p.toNat + sw a.w ∧ Calm b ∧ (sw a.w < 0 → sw a.w + 30 ≤ sw b.w) ∧ (0 ≤ sw a.w → min (sw a.w + 96) 1024 ≤ sw b.w) := by
  have p := UInt16.lt_iff_toNat_lt.1 hi
  rw [show (0xB000 : UInt16).toNat = 45056 from rfl] at p
  unfold airWays at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  have pull' : ((airMove a f).g, a.d) ∈ pulls := by cases f; exact pull; exact pulls_fall pull
  have ge := pulls_least pull'
  have we : (airMove a f).w = Smb.Routine.gravityVel 0 (airMove a f).g 0 4 a.w := by cases f <;> rfl
  have pe : (airMove a f).p = a.p + a.w := by cases f <;> rfl
  have de : (airMove a f).d = a.d := rfl
  have g90 := pulls_seven pull'
  by_cases d : a.w < 0x8000
  · have fall : f = true := by rw [ite_eq_left d] at hf; exact List.mem_singleton.1 hf
    have gd : (airMove a f).g = a.d := by rw [fall]; rfl
    obtain ⟨s, l⟩ := sw_dn d
    have w5 : a.w < 0x480 ∨ 0x500 ≤ a.w ∧ a.w < 0x510 ∧ (airMove a f).g = 0x90 := by rw [gd]; exact w.resolve_left fun k => u16_absurd d k
    obtain ⟨n, v⟩ := vel_low w5 g90
    rw [← we] at n v
    have nn := UInt16.lt_iff_toNat_lt.1 (calm_most n)
    have ww := UInt16.lt_iff_toNat_lt.1 (calm_most w5)
    rw [show (0x510 : UInt16).toNat = 1296 from rfl] at nn ww
    have bs : sw (airMove a f).w = (airMove a f).w.toNat := (sw_dn (UInt16.lt_iff_toNat_lt.2 (by show _ < 32768; omega))).1
    refine ⟨?_, .inr (by rw [de, ← gd]; exact n), fun k => by omega, fun _ => ?_⟩
    · rw [pe, UInt16.toNat_add, s]; omega
    · rcases v with v | ⟨v, e⟩
      · have := UInt16.le_iff_toNat_le.1 v
        rw [show (0x400 : UInt16).toNat = 1024 from rfl] at this
        omega
      · rw [e, sw_add (.inl v), s, gd]; omega
  · have u := u16_dn d
    obtain ⟨s, l, l'⟩ := sw_up u
    have e := vel_up (g := (airMove a f).g) u
    rw [← we] at e
    have k : sw (airMove a f).w = sw a.w + (airMove a f).g.toNat := by rw [e, sw_add (.inr u)]
    refine ⟨?_, ?_, fun _ => by omega, fun k => by omega⟩
    · rw [pe, UInt16.toNat_add]; rw [s] at up ⊢; omega
    · by_cases z : 0x8000 ≤ (airMove a f).w
      · exact .inl z
      · have z := (sw_dn ((u16_split _ _).resolve_right z)).1
        exact .inr (.inl (UInt16.lt_iff_toNat_lt.2 (by show _ < 1152; omega)))

theorem soon_lands : ∀ (n : Nat) (p w : Int) {a : AirS}, lands n p w = true → (a.g, a.d) ∈ pulls → p ≤ a.p.toNat → w ≤ sw a.w → Calm a → a.p < 0xB000 → Soon n a
  | 0, _, _, _, h, _, _, _, _, _ => by cases h
  | n + 1, p, w, a, h, pull, lp, lw, hw, hp => by
    unfold lands at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro b hb
    obtain ⟨e, s, k1, k2⟩ := low_move hb pull hp hw (by omega)
    by_cases f : 0xB000 ≤ b.p
    · exact .inl f
    have f' : b.p < 0xB000 := (u16_split _ _).resolve_right f
    have fn := UInt16.lt_iff_toNat_lt.1 f'
    rw [show (0xB000 : UInt16).toNat = 45056 from rfl] at fn
    refine .inr (soon_lands n _ _ (h.2.resolve_left fun q => by omega) (way_pulls hb pull) (by omega) ?_ s f')
    split
    · rcases Int.lt_or_le (sw a.w) 0 with z | z
      · have := k1 z; omega
      · have := k2 z; omega
    · have := k2 (by omega); omega

theorem lands_low : lands 40 0x9700 (-512) = true := by decide +kernel

/-- **On the floor within 40 movements.** -/
theorem soon_low {a : AirS} (pull : (a.g, a.d) ∈ pulls) (lo : 0x9700 ≤ a.p) (hi : a.p < 0xB000) (w : a.w < 0x200 ∨ 0xFE00 ≤ a.w) : Soon 40 a := by
  have lo := UInt16.le_iff_toNat_le.1 lo
  rw [show (0x9700 : UInt16).toNat = 38656 from rfl] at lo
  rcases w with w | w
  · have n := UInt16.lt_iff_toNat_lt.1 w
    rw [show (0x200 : UInt16).toNat = 512 from rfl] at n
    exact soon_lands 40 _ _ lands_low pull (by omega) (by rw [(sw_dn (UInt16.lt_iff_toNat_lt.2 (by show _ < 32768; omega))).1]; omega)
      (.inr (.inl (UInt16.lt_iff_toNat_lt.2 (by show _ < 1152; omega)))) hi
  · have n := UInt16.le_iff_toNat_le.1 w
    rw [show (0xFE00 : UInt16).toNat = 65024 from rfl] at n
    have u : 0x8000 ≤ a.w := UInt16.le_iff_toNat_le.2 (by show 32768 ≤ _; omega)
    exact soon_lands 40 _ _ lands_low pull (by omega) (by rw [(sw_up u).1]; omega) (.inl u) hi

/-! ## His routine -/

theorem leap_pull (p : UInt16) (xa : UInt8) : ((airMove (leap p xa) false).g, (airMove (leap p xa) false).d) ∈ pulls := by
  have t : ∀ x : Nat, x < 256 → ((airMove (leap 0 x.toUInt8) false).g, (airMove (leap 0 x.toUInt8) false).d) ∈ pulls := by native_decide
  have := t xa.toNat xa.toNat_lt
  rwa [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this

theorem way_d {a b : AirS} (h : b ∈ airWays a) : b.d = a.d := by
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  rfl

/-- **He is in the air behind the frame, as his routine left him.** `c` before it, `c'` behind it. The gravity is asked for behind it, so before a jump it may be anything. -/
theorem flies {c c' : Foot} {y : X} {m : Int} (pull : (c'.air.g, c'.air.d) ∈ pulls) (h : Way c) (ok : Round.Sane c.x) (mv : Round.Treads c y m c'.air) (st : c'.st ≠ 0)
    (row : c.st = 0 → c.air.p &&& 0xF00 = 0) (floor : c.st = 0 → c.air.p < 0xB100) (over : c.st ≠ 0 → c.air.p < 0xB000) (deep : c'.air.p < 0xB000)
    (slide : c'.p ≤ c.p + 640) (speed : c'.x.v = y.v ∨ c'.x.v = 0) (foot : c.st = 0 → 0x9700 < c.air.p → c'.air = c.air → c.p < 781056 ∨ sv c'.x.v ≤ 0) : Way c' := by
  have w0 (s0 : c.st = 0) : c.air.w = 0 := by
    cases h with
    | stands _ w => exact w
    | strong st _ => exact absurd s0 st
    | slips _ st _ => exact absurd s0 st
    | waited st _ => exact absurd s0 st
    | soon _ st _ _ => exact absurd s0 st
  generalize e : c'.air = b at *
  cases mv with
  | ground _ s0 _ =>
    by_cases hi : c.air.p ≤ 0x9700
    · exact .strong st (by rw [e]; exact .high pull hi)
    have lo : 0x9700 < c.air.p := (u16_split 0x9700 c.air.p).resolve_right hi
    rcases foot s0 lo rfl with k | k
    · exact .soon 40 st (by rw [e]; exact soon_low pull (UInt16.le_of_lt lo) deep (.inl (by rw [w0 s0]; decide))) (by omega)
    · obtain ⟨p1, p2, p3⟩ := row_a (row s0) hi deep
      refine .slips 0 st ⟨by omega, ⟨(c.air.p - 0xA000).toNat, UInt16.lt_iff_toNat_lt.1 p2, ?_⟩, k⟩
      rw [e, show (c.air.p - 0xA000).toNat.toUInt16 = c.air.p - 0xA000 from UInt16.ofNat_toNat]
      unfold plain slid
      rw [p3, w0 s0]
  | jump _ _ s0 _ p5 _ => exact .strong st (by rw [e]; exact (Strong.leap (row s0) p5 (floor s0) c.x.xa).1)
  | flight a5 l3 s0 st0 hi sl hy way =>
    cases h with
    | stands k _ => exact absurd k s0
    | strong _ s => exact .strong st (by rw [e]; exact s.move hi sl way)
    | waited _ s => exact .waited st (by rw [e]; exact (late_facts s).2 _ way deep)
    | soon n _ s place =>
      cases n with
      | zero => exact s.elim
      | succ n => exact .soon n st (by rw [e]; exact (s _ way).resolve_left fun q => u16_absurd deep q) (by omega)
    | slips k _ s =>
      obtain ⟨f, hf, q⟩ := s.path
      have t := slid_table c.air.d (way_d way ▸ pulls_d pull) f hf k (by have := s.few; omega)
      rw [← q] at t
      have t := (Bool.or_eq_true_iff.1 t).resolve_left fun q => u16_absurd (over s0) (of_decide_eq_true q)
      have dn : c.air.w < 0x8000 := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).2
      have be : b = airMove c.air true := by simpa [airWays, dn] using way
      have q' : plain b = slid f.toUInt16 c.air.d (k + 1) := by rw [be]; show airMove (plain c.air) true = airMove (slid f.toUInt16 c.air.d k) true; rw [q]
      have bd : b.d = c.air.d := by rw [be]; rfl
      have t := slid_table c.air.d (way_d way ▸ pulls_d pull) f hf (k + 1) (by have := s.few; omega)
      rw [← q'] at t
      have t := (Bool.or_eq_true_iff.1 t).resolve_left fun q => u16_absurd deep (of_decide_eq_true q)
      have few := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1
      have tr := (treads_speed ok (Round.Treads.flight a5 l3 s0 st0 hi sl hy way)).2.2
      have sk := s.speed
      refine .slips (k + 1) st ⟨few, ⟨f, hf, by rw [e, bd]; exact q'⟩, ?_⟩
      rcases speed with v | v
      · rw [v]; omega
      · rw [v]; show (0 : Int) ≤ _; omega

#print axioms soon_low
#print axioms flies
end Smb.Level.Surface.FrontOf

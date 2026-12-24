import Smb.Level.Stride

/-!
# How far Mario can be after `n` frames in normal control

The envelope is the opening one (`Opening33Envelope`): `gain i m` bounds the way made in `i` frames, `m` of them with
forward speed among the first twelve. Here it is stated for `pace` and for one frame as it really runs: at most one run of
his routine, then at most one push out of a wall, then at most a full stop. A frame in which his routine does not run costs
no more than a pixel.
-/
namespace Smb.Level.Stride
open Smb.Model.Play Smb.Sim Smb.Bound.SpeedLink Smb.Bound.SpeedPlay Smb.Bound.Opening33

/-- The envelope at the position `p` with the speed cells `x`. -/
structure Env (base offset i m : Nat) (p : Nat) (x : X) : Prop where
  count : m ≤ min i 12
  position : p + offset ≤ base + gain i m
  velocity : (credit x).toNat ≤ limit m (i-12)
  direction : 0 < forward x.v → x.md = 1
  slow : i < 12 → (mag x.v).toNat ≤ 2*i ∧ x.xa.toNat ≤ 2*i ∧ x.rs = 0

theorem rest_credit (x : X) (v : x.v = 0) : credit x = 559 := by
  cases x; simp only [credit, forward] at *; bv_decide

/-- A full stop, whatever becomes of the fraction, and at most a pixel. -/
theorem Env.halt {base offset i m p p'} {x : X} (h : Env base offset i m p x) (hp : p' ≤ p + 256) (v : UInt8) (hv : v = x.v ∨ v = 0) :
    Env base offset (i+1) m p' { x with v } := by
  obtain ⟨count, pos, vel, dir, slow⟩ := h
  have key : credit { x with v } ≤ credit x ∧ (0 < forward v → x.md = 1) ∧ mag v ≤ mag x.v := by
    cases x; simp only [credit, forward, mag] at *; bv_decide
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨by omega, ?_, ?_, k2, ?_⟩
  · unfold gain at *
    by_cases e : i < 12
    · rw [show i+1-12 = i-12 by omega]; omega
    · rw [show i+1-12 = i-12+1 by omega, back]; omega
  · have := UInt16.le_iff_toNat_le.1 k1
    unfold limit at *; omega
  · intro e
    obtain ⟨u, w, z⟩ := slow (by omega)
    have := UInt8.le_iff_toNat_le.1 k3
    exact ⟨by simp only; omega, by simp only; omega, z⟩

/-- A stop without loss of a frame. -/
theorem Env.stop {base offset i m p} {x : X} (h : Env base offset i m p x) (v : UInt8) (hv : v = x.v ∨ v = 0) :
    Env base offset i m p { x with v } := by
  obtain ⟨count, pos, vel, dir, slow⟩ := h
  have key : credit { x with v } ≤ credit x ∧ (0 < forward v → x.md = 1) ∧ mag v ≤ mag x.v := by
    cases x; simp only [credit, forward, mag] at *; bv_decide
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨count, pos, Nat.le_trans (UInt16.le_iff_toNat_le.1 k1) vel, k2, fun e => ?_⟩
  obtain ⟨u, w, z⟩ := slow e
  exact ⟨Nat.le_trans (UInt8.le_iff_toNat_le.1 k3) u, w, z⟩

theorem rate (x : X) (ok : speedOk x.v = true) :
    (forward x.v).toNat ≤ 40 ∧ (forward x.v).toNat * 256 ≤ (credit x).toNat := by
  have a : forward x.v ≤ 40 ∧ forward x.v * 256 ≤ credit x := by
    cases x; simp only [speedOk, credit, forward] at *; bv_decide
  simp only [UInt16.le_iff_toNat_le, UInt16.toNat_mul, UInt16.reduceToNat] at a
  omega

theorem carry (x y : X) (m k n : Nat) (h : credit y ≤ credit x + n.toUInt16)
    (small : n ≤ 456) (old : (credit x).toNat ≤ limit m k) : (credit y).toNat ≤ limit m k + n := by
  rw [UInt16.le_iff_toNat_le, UInt16.toNat_add] at h
  simp at h
  omega

set_option maxHeartbeats 1400000 in
/-- **One run of his routine.** `y` is the speed after the physics, `w` what the screen's edge and a wall leave of it. -/
theorem Env.move {base offset i m p p'} {x : X} (h : Env base offset i m p x) (good : speedOk x.v = true)
    {st lr area ab timer engine sb coll : UInt8} {y : X} (step : y = stepX x st lr area ab timer engine sb coll) (ok : speedOk y.v = true)
    {w : UInt8} (stop : w = y.v ∨ w = 0) (hp : p' ≤ p + (if 0 < forward y.v then (forward y.v).toNat * 16 else 256)) :
    ∃ l, (12 ≤ i → l = m) ∧ Env base offset (i+1) l p' (stopped y w) := by
  have post := stopped_ok y w stop
  dsimp only at post
  obtain ⟨dir, magLe, creditLe, zero⟩ := post
  have ml := UInt8.le_iff_toNat_le.mp magLe
  have cl := UInt16.le_iff_toNat_le.mp creditLe
  have xa : (stopped y w).xa = y.xa := rfl
  have rs : (stopped y w).rs = y.rs := rfl
  have vv : (stopped y w).v = w := rfl
  obtain ⟨cap, frac⟩ := rate y ok
  obtain ⟨count, position, velocity, direction, slow⟩ := h
  generalize stopped y w = t at *
  by_cases e : i < 12
  · obtain ⟨u, w', s⟩ := slow e
    let n := (2*i).toUInt8
    have nn : n.toNat = 2*i := by simp [n]; omega
    have en := early x st lr area ab timer engine sb coll n (UInt8.le_iff_toNat_le.2 (by rw [nn]; simp; omega)) (UInt8.le_iff_toNat_le.mpr (by rw [nn]; exact u))
      (UInt8.le_iff_toNat_le.mpr (by rw [nn]; exact w')) s direction
    dsimp only at en
    rw [← step] at en
    obtain ⟨mv, av, rv, cv⟩ := en
    have small : (mag t.v).toNat ≤ 2*(i+1) ∧ t.xa.toNat ≤ 2*(i+1) ∧ t.rs = 0 := by
      rw [xa, rs]
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, UInt8.reduceToNat] at mv av
      exact ⟨by omega, by omega, rv⟩
    have inc := carry x y m (i-12) 304 cv (by decide) velocity
    unfold gain at position
    rw [show i-12 = 0 by omega, back] at position
    split at hp
    · refine ⟨m+1, by omega, by omega, ?_, ?_, dir, fun _ => small⟩
      · unfold gain
        rw [show i+1-12 = 0 by omega, back, front]
        unfold dist limit at *
        omega
      · unfold limit at *; omega
    · rename_i no
      have zc := zero (by bv_decide)
      refine ⟨m, fun _ => rfl, by omega, ?_, ?_, dir, fun _ => small⟩
      · unfold gain
        rw [show i+1-12 = 0 by omega, back]; omega
      · simp only [zc, UInt16.reduceToNat]; unfold limit; omega
  · have en := late x st lr area ab timer engine sb coll good direction
    rw [← step] at en
    have inc := carry x y m (i-12) 456 en (by decide) velocity
    refine ⟨m, fun _ => rfl, by omega, ?_, ?_, dir, fun h => by omega⟩
    · unfold gain at *
      rw [show i+1-12 = i-12+1 by omega, back]
      unfold dist limit at *
      split at hp <;> omega
    · unfold limit at *; omega

/-! ## On RAM -/

theorem px_pos (r : Ram) : Push.px r = (hc r).P.toNat := by
  have key : ∀ h l : UInt8, 256 * h.toNat + l.toNat = (h.toUInt16 <<< 8 ||| l.toUInt16).toNat := by
    intro h l
    have e : h.toUInt16 <<< 8 ||| l.toUInt16 = h.toUInt16 * 256 + l.toUInt16 := by bv_decide
    rw [e, UInt16.toNat_add, UInt16.toNat_mul]
    have := h.toNat_lt
    have := l.toNat_lt
    simp
    omega
  exact key _ _

/-- The cells `pace` and `edge` read. -/
def track : List UInt16 := [0x6D, 0x86, 0x400, 0x71A, 0x71C, 0x71B, 0x71D, 0x3A1]

theorem pos_bytes (h l : UInt8) : ((pos16 h l) >>> 8).toUInt8 = h ∧ (pos16 h l).toUInt8 = l := by
  unfold pos16; constructor <;> bv_decide

/-- `r'` is `r` but for the position `p`. -/
theorem nudged {r r' : Ram} {a : HC} (ha : hc r = a) (e : ∀ i ∈ track, i ≠ 0x6D → i ≠ 0x86 → r' i = r i) :
    q32 (hc r') = q32 (nudge a (hc r').P) ∧ edge (hc r') = edge a ∧ shown (hc r') = shown (nudge a (hc r').P) := by
  subst ha
  have b := pos_bytes (r' 0x6D) (r' 0x86)
  have e1 := e 0x400 (by decide) (by decide) (by decide)
  have e2 := e 0x71A (by decide) (by decide) (by decide)
  have e3 := e 0x71C (by decide) (by decide) (by decide)
  have e4 := e 0x71B (by decide) (by decide) (by decide)
  have e5 := e 0x71D (by decide) (by decide) (by decide)
  have e6 := e 0x3A1 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [q32, nudge, hc, HC.D, HC.P, HC.L, b.1, b.2, e1, e2, e3]
  · simp only [edge, hc, HC.L, HC.R, e2, e3, e4, e5, e6]
  · simp only [shown, nudge, hc, HC.D, HC.P, HC.L, b.1, b.2, e2, e3]

/-- The ways a push can move him. -/
theorem push_ways {r r' : Ram} (p : Push.Pushed r r') :
    ((hc r').P = (hc r).P ∨ (hc r').P = (hc r).P - 1 ∨ (hc r').P = (hc r).P + 1 ∧ ((hc r).spd - 1) &&& 0x80 ≠ 0) ∧
      (r' 0x57 = r 0x57 ∨ r' 0x57 = 0) := by
  obtain ⟨_, ⟨a, b, c⟩ | ⟨a, ⟨_, b⟩ | ⟨s, b⟩⟩⟩ := p
  · exact ⟨.inl (by simp only [hc, HC.P, b, c]), .inl a⟩
  · rw [px_pos, px_pos] at b
    exact ⟨.inr (.inl (UInt16.toNat_inj.1 (by
      rw [b, UInt16.toNat_sub]; simp; have := (hc r).P.toNat_lt; omega))), .inr a⟩
  · rw [px_pos, px_pos] at b
    exact ⟨.inr (.inr ⟨UInt16.toNat_inj.1 (by rw [b, UInt16.toNat_add]; simp), s⟩), .inr a⟩

/-- The screen is to the left of him, in pixels. -/
theorem left_le (a : HC) : a.L.toNat * 256 < (q32 a).toNat := by
  have h : a.L.toUInt32 * 256 < q32 a := by
    obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
    simp only [q32, HC.P, HC.L, HC.D, pos16]
    bv_decide
  have k := UInt32.lt_iff_toNat_lt.1 h
  rw [UInt32.toNat_mul] at k
  simp at k
  have := a.L.toNat_lt
  omega

end Smb.Level.Stride

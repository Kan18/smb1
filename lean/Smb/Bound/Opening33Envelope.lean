import Smb.Bound.Opening33Ram

/-! Count only the forward pre-collision speeds among the first twelve
updates. Every other update then costs at most one pixel and leaves credit
at its floor (or preserves it on pause). After twelve use the general rate.
The small final enumeration is over thirteen counts, not game states. -/
namespace Smb.Bound.Opening33
open Smb.Model.Game Smb.Model.Play SpeedLink SpeedPlay SurfaceTiming

def limit (m k : Nat) := 559 + 304*m + 456*k
def dist (m k : Nat) := min 40 (limit m k / 256) * 16

def front : Nat → Nat
  | 0 => 0
  | m+1 => front m + dist (m+1) 0

def back (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => back m k + max 256 (dist m (k+1))

def gain (i m : Nat) := 256*(min i 12-m) + front m + back m (i-12)

structure Within (base offset i m : Nat) (r : Ram) : Prop where
  count : m ≤ min i 12
  position : pos r + offset ≤ base + gain i m
  velocity : (credit (readX r)).toNat ≤ limit m (i-12)
  direction : 0 < forward (readX r).v → (readX r).md = 1
  slow : i < 12 → (mag (readX r).v).toNat ≤ 2*i ∧
    (readX r).xa.toNat ≤ 2*i ∧ (readX r).rs = 0

theorem Within.transport {base offset i m r t} (h : Within base offset i m r) (cells : hc t = hc r)
    (x : readX t = readX r) : Within base offset i m t := by
  refine ⟨h.count,?_,x ▸ h.velocity,x ▸ h.direction,x ▸ h.slow⟩
  simpa only [pos,cells] using h.position

theorem Within.wait {base offset i m r} (h : Within base offset i m r) : Within base offset (i+1) m r := by
  obtain ⟨count,p,v,d,s⟩ := h
  refine ⟨by omega,?_,by unfold limit at *; omega,d,?_⟩
  · unfold gain at *
    by_cases e : i < 12
    · rw [show i+1-12 = i-12 by omega]; omega
    · rw [show i+1-12 = i-12+1 by omega,back]; omega
  · intro e
    obtain ⟨u,w,z⟩ := s (by omega)
    exact ⟨by omega,by omega,z⟩

private theorem rate (x : X) (ok : speedOk x.v = true) :
    (forward x.v).toNat ≤ 40 ∧ (forward x.v).toNat * 256 ≤ (credit x).toNat := by
  have a : forward x.v ≤ 40 ∧ forward x.v * 256 ≤ credit x := by
    cases x; simp only [speedOk,credit,forward] at *; bv_decide
  simp only [UInt16.le_iff_toNat_le,UInt16.toNat_mul,UInt16.reduceToNat] at a
  omega

private theorem carry (x y : X) (m k n : Nat) (h : credit y ≤ credit x + n.toUInt16)
    (small : n ≤ 456) (old : (credit x).toNat ≤ limit m k) :
    (credit y).toNat ≤ limit m k + n := by
  rw [UInt16.le_iff_toNat_le,UInt16.toNat_add] at h
  simp at h
  omega

set_option maxHeartbeats 1400000

theorem Within.moveCount {base offset i m r a b} (h : Within base offset i m r) (j : J r) (world : leftL r < 0xFF00)
    (active : afterPause r a b 0x776 &&& 1 = 0) (spring : controlRam r a b 0x70E = 0) :
    ∃ l, (12 ≤ i → l = m) ∧ Within base offset (i+1) l (normalEnd (controlRam r a b)) := by
  let q := controlRam r a b
  let z := source q
  let x := readX r
  let y := readX (raw z)
  let t := normalEnd q
  change ∃ l, (12 ≤ i → l = m) ∧ Within base offset (i+1) l t
  have step : y = stepX x (z 0x1D) (z 0x0C) (z 0x74E) (z 0x0A) (z 0x783) (z 0x0E) (z 0x6FC) (z 0x490) := by
    rw [show x = readX z from (source_x r a b).symm]
    exact read_raw z
  obtain ⟨ok,stop,p⟩ := displacement j world active spring
  change pos t ≤ pos r + (if 0 < forward y.v then (forward y.v).toNat * 16 else 256) at p
  have post := stopped_ok y (t 0x57) stop
  dsimp only at post
  rw [← show readX t = stopped y (t 0x57) from end_x q] at post
  obtain ⟨dir,magLe,creditLe,zero⟩ := post
  have ml := UInt8.le_iff_toNat_le.mp magLe
  have cl := UInt16.le_iff_toNat_le.mp creditLe
  have xa : (readX t).xa = y.xa := by rw [show readX t = _ from end_x q]; rfl
  have rs : (readX t).rs = y.rs := by rw [show readX t = _ from end_x q]; rfl
  obtain ⟨cap,frac⟩ := rate y ok
  obtain ⟨count,position,velocity,direction,slow⟩ := h
  by_cases e : i < 12
  · obtain ⟨u,w,s⟩ := slow e
    let n := (2*i).toUInt8
    have nn : n.toNat = 2*i := by simp [n]; omega
    have en := early x (z 0x1D) (z 0x0C) (z 0x74E) (z 0x0A) (z 0x783) (z 0x0E) (z 0x6FC) (z 0x490)
      n (by change n.toNat ≤ 22; omega) (UInt8.le_iff_toNat_le.mpr (by rw [nn]; exact u))
      (UInt8.le_iff_toNat_le.mpr (by rw [nn]; exact w)) s direction
    dsimp only at en
    rw [← step] at en
    obtain ⟨mv,av,rv,cv⟩ := en
    have small : (mag (readX t).v).toNat ≤ 2*(i+1) ∧
        (readX t).xa.toNat ≤ 2*(i+1) ∧ (readX t).rs = 0 := by
      rw [xa,rs]
      simp only [UInt8.le_iff_toNat_le,UInt8.toNat_add,UInt8.reduceToNat] at mv av
      exact ⟨by omega,by omega,rv⟩
    have inc := carry x y m (i-12) 304 cv (by decide) velocity
    unfold gain at position
    rw [show i-12 = 0 by omega,back] at position
    split at p
    · refine ⟨m+1,by omega,by omega,?_,?_,dir,fun _ => small⟩
      · unfold gain
        rw [show i+1-12 = 0 by omega,back,front]
        unfold dist limit at *
        omega
      · unfold limit at *; omega
    · rename_i no
      have zc := zero (by bv_decide)
      refine ⟨m,fun _ => rfl,by omega,?_,?_,dir,fun _ => small⟩
      · unfold gain
        rw [show i+1-12 = 0 by omega,back]; omega
      · simp only [zc,UInt16.reduceToNat]; unfold limit; omega
  · have good : speedOk x.v = true := by
      simp only [J,jc,Bool.and_eq_true,hc] at j
      change speedOk (r 0x57) = true; simp only [j]
    have en := late x (z 0x1D) (z 0x0C) (z 0x74E) (z 0x0A) (z 0x783) (z 0x0E) (z 0x6FC) (z 0x490) good direction
    rw [← step] at en
    have inc := carry x y m (i-12) 456 en (by decide) velocity
    refine ⟨m,fun _ => rfl,by omega,?_,?_,dir,fun h => by omega⟩
    · unfold gain at *
      rw [show i+1-12 = i-12+1 by omega,back]
      unfold dist limit at *
      split at p <;> omega
    · unfold limit at *; omega

#print axioms Within.moveCount
end Smb.Bound.Opening33

import Smb.Bound.Opening33Physics
import Smb.Bound.SurfaceNormal

/-! Strengthen SpeedLink's measure near the left clamp. Adapted from
an earlier C model and SurfaceCollision. We reserve two pixels less one
subpixel, covering a clamp with arbitrary fraction and a rightward push. -/
namespace Smb.Bound.Opening33
open Smb.Model.Play Smb.Model.Game Smb.Sim SpeedLink SpeedPlay SurfaceTiming

def padded (a : HC) : UInt32 :=
  let floor := a.L.toUInt32 * 256 + 511
  if phi32 a < floor then floor else phi32 a

def pos (r : Ram) := (padded (hc r)).toNat

theorem dominates (r : Ram) : phi r ≤ pos r := by
  unfold pos phi padded
  dsimp only
  split
  · rename_i h; exact Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp h)
  · exact Nat.le_refl _

-- Definitional copy of the private SurfaceCollision.push, to use collision.
private def push (a : HC) (i : UInt8) : HC :=
  let l := i == 1 && a.spd < 0x80
  let r := i == 2 && 0x80 ≤ a.spd-1
  let p := if l then a.P-1 else if r then a.P+1 else a.P
  {a with
    pg := (p >>> 8).toUInt8
    px := p.toUInt8
    spd := if l || r then 0 else a.spd
    t785 := if l || r then 0x10 else a.t785}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem travel (a : HC) (v : UInt8) (td lk zs : Bool) (i : UInt8)
    (j : jc a = true) (world : a.L < 0xFF00) (ok : speedOk v = true) :
    let b := push (stepC a .move v td lk zs 0 true) i
    (b.spd = v ∨ b.spd = 0) ∧
    padded b ≤ padded a + (if 0 < forward v then (forward v).toUInt32 * 16 else 256) := by
  cases a
  simp only [push,stepC,jc,j3,onScr,forward,speedOk,padded,phi32,HC.P,HC.R,HC.L,HC.D,pos16] at *
  bv_decide

def source (q : Ram) := jumpApply (crouchApply (ctrlInApply q))

private theorem pre_gfx (q : Ram) :
    pos (normalEnd q) = pos (bgcApply (preProbe q)) ∧
    normalEnd q 0x57 = bgcApply (preProbe q) 0x57 := by
  let y := relApply (postPlayer q)
  have keep (i : UInt16) (h : gfxW.contains i = false) : gfxApply y i = y i := gfxApply_keep y h
  change (padded (hc (gfxApply y))).toNat = _ ∧ gfxApply y 0x57 = _
  simp (disch := decide) only [padded,phi32,HC.D,HC.L,HC.P,hc,pos,keep]
  exact ⟨rfl,rfl⟩

theorem displacement {r : Ram} {a b : UInt8}
    (j : J r) (world : leftL r < 0xFF00) (active : afterPause r a b 0x776 &&& 1 = 0)
    (spring : controlRam r a b 0x70E = 0) :
    let q := controlRam r a b
    let v := raw (source q) 0x57
    speedOk v = true ∧ (normalEnd q 0x57 = v ∨ normalEnd q 0x57 = 0) ∧
    pos (normalEnd q) ≤ pos r + (if 0 < forward v then (forward v).toNat * 16 else 256) := by
  intro q v
  have hs : speedOk (r 0x57) = true ∧ r 0x3A1 = 0 := by
    simp only [J,jc,Bool.and_eq_true,beq_iff_eq,hc] at j; simp only [j,and_self]
  obtain ⟨ok,zs,eq⟩ := play_concrete r _ q (pause_cells ..) active (core_cells _) spring hs.1 hs.2
  let i := pushCode (bgcImpede (preProbe q))
  have c : hc (bgcApply (preProbe q)) = push (hc (preProbe q)) i := collision _
  rw [show hc (preProbe q) = _ from eq] at c
  have t := travel (hc r) v (tdecOf (afterPause r a b)) (!(ctrl2Apply (raw (source q)) 0x723 == 0)) zs i j world ok
  dsimp only at t
  erw [← c] at t
  rw [(pre_gfx q).1,(pre_gfx q).2]
  refine ⟨ok,t.1,?_⟩
  have h := t.2
  rw [UInt32.le_iff_toNat_le,UInt32.toNat_add] at h
  unfold pos
  split <;> rename_i d <;> simp only [d,ite_true,ite_false,UInt32.toNat_mul,UInt16.toNat_toUInt32,UInt32.reduceToNat] at h <;> omega

#print axioms displacement
end Smb.Bound.Opening33

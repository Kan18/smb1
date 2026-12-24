import Smb.Level.Surface.ScoreCount
import Smb.Level.Surface.CommonSet

/-!
# The count of the scores, carried beside the common class

`Busied.count`: a tick from normal control or an injury, with the count `w` in front: behind it `v` is left, and `v` and the points added in the tick (`paid`) are at most `w` and the flat goombas that got up (`woken`).
`count_kept`: with any `B` that says what is known at the count `w`, the count is a class as `Kept` asks for.
-/
namespace Smb.Level.Surface.Score
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {n q m w : Nat} {c c' : Plan.Core}

theorem _root_.Smb.Level.Surface.Common.Busied.roams (b : Smb.Level.Surface.Common.Busied n q c) : Has stRoam c.p.ram :=
  (roam_or_leaves b.roamed.entry.ram).resolve_left fun l => by
    rcases b.mode with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases l with l | l | l <;> rw [e] at l <;> exact absurd l (by decide)

/-- **A tick pays from the count.** -/
theorem _root_.Smb.Level.Surface.Common.Busied.count (b : Smb.Level.Surface.Common.Busied n q c) (h : Count w c.p.ram) (t : Tick oneOne c m c') :
    ∃ v, v + paid c.p.ram c'.p.ram ≤ w + woken c.p.ram c'.p.ram ∧ Count v c'.p.ram :=
  h.next b.roamed.entry b.roams t

theorem count_kept {B : Nat → Nat → Plan.Core → Prop} (start : ∀ {q c}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → B most q c)
    (next : ∀ {w v n q c c'}, q < 1415 → B w q c → Smb.Level.Surface.Common.Busied n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) → v + paid c.p.ram c'.p.ram ≤ w + woken c.p.ram c'.p.ram → B v (q + 1) c') :
    Smb.Level.Surface.Common.Kept fun q c => ∃ w, Count w c.p.ram ∧ B w q c where
  start a d h := ⟨most, h.count, start a d h⟩
  next a s b t o := let ⟨_, k, s⟩ := s; let ⟨v, e, k'⟩ := b.count k t; ⟨v, k', next a s b t o e⟩

#print axioms Smb.Level.Surface.Common.Busied.count
#print axioms count_kept
end Smb.Level.Surface.Score

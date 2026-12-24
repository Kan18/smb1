import Smb.Sim.Leaf
import Smb.Sim.Table
import Smb.Sim.Move

/-!
# Chaining functional segments without unfolding

`FSeg a b s D f`: from `At a s`, every prefix before `b` is safe and runs in `D`; at `b`, `At b s` and RAM
agrees with `f` of the starting RAM outside `Junk`. `fseg_comp` chains two of them; it needs only that the
second function respects `Junk` (its `…_respects` lemma), never a function's body.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

def FSeg (a b : UInt16) (s : UInt8) (D : UInt16 → Bool) (f : Ram → Ram) : Prop :=
  SegOk (fun c => At a s c) D b (fun c c' => At b s c' ∧ Agree Junk c'.p.ram (f c.p.ram) ∧ Above s c.p.ram c'.p.ram)

theorem fseg_comp {a b c : UInt16} {s : UInt8} {D₁ D₂ : UInt16 → Bool} {f g : Ram → Ram}
    (h₁ : FSeg a b s D₁ f) (h₂ : FSeg b c s D₂ g) (hg : Respects Junk g) (hd : D₁ c = false) (hne : b ≠ c) :
    FSeg a c s (fun x => D₁ x || x == b || D₂ x) (g ∘ f) := by
  have h := seg_comp h₁ h₂ (fun _ _ _ q => q.1) hd hne
  refine seg_mono h (fun _ e => e) ?_
  rintro c₀ c₂ - ⟨c₁, ⟨-, a₁, b₁⟩, ⟨at₂, a₂, b₂⟩⟩
  exact ⟨at₂, agree_comp hg a₁ a₂, b₁.trans b₂⟩

end Smb.Sim

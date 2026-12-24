import Smb.Level.Play.SizedFrame

/-!
# The second half of a frame that ends in normal control, at any size

`Kit.back_alive`: read from the trip `tailBack`, his place and what `$57` is made of are as they were at the enemies.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride

variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {b s l : Nat} {r r' : Ram}

/-- Behind the enemies he is in normal control: nothing has struck him. -/
theorem Kit.back_alive (t : Trip true true (foes [0x70B] []) (effs2 k.tailBack) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (e8 : r' 0x0E = 8) : Drift r r' ∧ r' 9 = r 9 := by
  have rest {lo : Cells} {x : Ram} (T : Truck k.watch A.listEnd b s l x)
      (t : Trip true true (foes [0x70B] lo) [(.opt, Struck [0xB], foes [0x70B] small), (.must, LoadEff A, foes [0x70B] small)] x r') :
      Drift x r' ∧ r' 9 = x 9 ∧ r' 0x0E = x 0x0E := by
    rcases t.opt with t | ⟨u, v, s1, h2, t⟩
    · obtain ⟨d, _, e⟩ := load_end ex1 hb t T
      exact ⟨d, e _ (by simp), e _ (by simp)⟩
    · obtain ⟨_, l2, e2, _⟩ := struck h2
      obtain ⟨_, _, e⟩ := load_end ex1 hb t ((T.congr (foes_quiet s1).load).congr l2)
      rw [e _ (by simp), List.mem_singleton.1 e2] at e8
      exact absurd e8 (by decide)
  rcases Trip.opt t with t | ⟨x, w, h1, h2, t⟩
  · obtain ⟨d, e, _⟩ := rest T t
    exact ⟨d, e⟩
  · obtain ⟨_, l2, e1, _⟩ := struck h2
    obtain ⟨_, _, e⟩ := rest ((T.congr (foes_quiet h1).load).congr l2) t
    rw [e8] at e
    rw [← e] at e1
    exact absurd e1 (by decide)

end Smb.Level.Play

import Smb.Level.Surface.HaltHead
import Smb.Level.Surface.HaltTail3
import Smb.Level.Surface.HaltTail4
import Smb.Level.Surface.HaltTail6
import Smb.Level.Surface.HaltTail8
import Smb.Level.Surface.HaltFrame
import Smb.Level.Surface.WideStrides

/-!
# The frames that stop him

`Nearing.ends`: one tick from normal control by the pole, small, whatever the enemies do. Behind it he is in normal control, or he holds the pole, or he goes into a pipe or a hole, or he is
stopped (`Arrested`). `strides_of_ends`: so for `Strides` only the ticks are left that keep him in normal control and those that take him to the pole.
Nothing is said of where the enemies are. What `Nearing` does not say, and is asked for here, is in `Ranged`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Bound.SpeedLink (HC hc)

variable {X G : Smb.Level.Cls} {P : Nat → Smb.Level.Cls} {q n : Nat} {c c' : Plan.Core}

/-- **What the frame needs besides `Nearing`**: at most `640 * n` from pixel 40; for `n = 1261` this is pixel 3192.5. -/
structure Ranged (n : Nat) (r : Ram) : Prop where
  hale : Hale r
  size : r 0x70B = 0
  low : 2683 ≤ Scroll.screen r
  place : pace r ≤ 40 * 256 + 640 * n

/-- How a tick from there ends. -/
inductive TickEnds (n : Nat) (c' : Plan.Core) : Prop
  | free (calm : Calm8 c'.p.ram) (ranged : Ranged (n + 1) c'.p.ram)
  | grabs (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5)
  | leaves (h : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  | halts (h : Arrested c')

theorem Ranged.screen {r : Ram} (h : Ranged n r) (hn : n < 1262) (world : (hc r).L < 0xFF00) : Scroll.screen r ≤ 3196 := by
  have w : Scroll.screen r < 0xFF00 := by rw [screen_left]; exact UInt16.lt_iff_toNat_lt.1 world
  have lo := h.low
  obtain ⟨b1, b2⟩ := shown_right h.hale.firm.shown (by omega) w
  have a := place_of_pace h.hale.firm.shown world (n := 3195) (by have := h.place; omega) (by decide)
  omega

theorem _root_.Smb.Level.Surface.Halt.halt_tails : ∀ e ∈ ([3, 6, 8, 4] : List UInt8), Halt.tailOk e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl | rfl)
  · exact Halt.halt_tail3
  · exact Halt.halt_tail6
  · exact Halt.halt_tail8
  · exact Halt.halt_tail4

theorem Nearing.ends (h : Nearing q c) (p : Ranged n c.p.ram) (hn : n < 1262) (world : (hc c.p.ram).L < 0xFF00) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ TickEnds n c' := by
  have sc := p.screen hn world
  have x := Halt.free_frame_of ⟨_, Halt.halt_head⟩ Halt.halt_tails h.entry h.untouched.task
    ⟨p.hale, h.calm.engine, h.calm.timer, p.size, h.calm.small, p.place, p.low, Nat.le_refl _⟩ hn (by omega)
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x.2 m c' t
  refine ⟨m1, ?_⟩
  cases e.ram.2 with
  | free k => exact .free ⟨k.engine, k.timer, k.small⟩ ⟨k.hale, k.size, k.low, k.place⟩
  | pole k => exact .grabs k
  | down k => exact .leaves k.symm
  | halted k =>
    refine .halts ⟨k.state, k.low, by have := k.high; omega, k.how.imp (fun ⟨a, b, u, s, w⟩ => ⟨.inl a, b, u, s, Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)⟩) id⟩

/-- **`Strides` without the frames that stop him.** `carry` says that he is `Ranged` short of pixel 3192.5. Then only two kinds of ticks are left: he stays in normal control (`goes`), or he
takes hold of the pole (`grabs`). Being stopped, a pipe and a hole need nothing more. -/
theorem strides_of_ends (carry : ∀ {q c}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → Ranged 1261 c.p.ram ∧ (hc c.p.ram).L < 0xFF00)
    (goes : ∀ {k q c c'}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → P k q c → Tick oneOne c 1 c' → Calm8 c'.p.ram → Ranged 1262 c'.p.ram →
      P k (q + 1) c' ∨ c'.p.ram 0x09 ≠ c.p.ram 0x09 ∧ P (k + 1) (q + 1) c')
    (grabs : ∀ {k q c c'}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → P k q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 →
      c'.p.ram 0x747 = 0 ∧ (0xA2 ≤ c'.p.ram 0xCE → 8 ≤ k) ∧ G (q + 1) c') : Strides X P G where
  tick := fun {k q c c'} lo hi h x p t => by
    obtain ⟨po, w⟩ := carry lo hi h x
    cases ((h.ends po (by decide) w).2 1 c' t).2 with
    | free calm po' =>
      rcases goes lo hi h x p t calm po' with a | ⟨turn, a⟩
      · exact .paused calm a
      · exact .goes turn calm a
    | grabs on =>
      obtain ⟨f, n, g⟩ := grabs lo hi h x p t on
      exact .grabs on f n g
    | leaves l => exact .leaves l
    | halts a => exact .halts a

#print axioms Nearing.ends
#print axioms strides_of_ends
end Smb.Level.Surface.Wide

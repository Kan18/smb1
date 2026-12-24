import Smb.Level.Play.BounceFar
import Smb.Level.Surface.UnstruckRun
import Smb.Level.Surface.CastleWay

/-!
# No block is bouncing in front of the pole

The numbers of 1-1 for BounceFar.lean: the last place where he can strike a block is pixel 2751, and ten frames can still score. Then the blocks are at rest from pixel 3089 on.

* `Resting Score c`: what is carried; `Score s r` says that at most `s` frames can still score.
* `Risen.resting`: it holds when he comes out of the exit pipe. `Resting.idle`: from pixel 3097 on it gives `Home.idle`.
* `Steady Score`: what is still asked for of a tick. `Resting.next`: with it a tick keeps `Resting`.
-/
namespace Smb.Level.Surface.Blocks
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Bounce (Range Restful Advance AtRest)

/-! ## The level's numbers, places in 1/256 pixel -/

/-- Three for each of two goombas (`Score.most`), and four frames more: a flat goomba that gets up again, and his injury. -/
def scores : Nat := 10
def range : Range := { lastHit := Unstruck.from_, rim := 790656, scores := scores }
/-- Pixel 3097. In front of the pole he is right of it. -/
def near : Nat := 792832

theorem fits : range.Fits := by unfold Range.Fits range Unstruck.from_ scores; decide
theorem before : range.rim < near := by decide

/-! ## The class -/

variable {Score : Nat → Ram → Prop} {c c' : Plan.Core} {r : Ram}

def Resting (Score : Nat → Ram → Prop) (r : Ram) : Prop := ∃ s, Restful range pace s r ∧ Score s r

theorem risen_cells : (([0x26, 0x27, 0x3EC, 0x3ED] : List UInt16).all fun a => (gAt Smb.Bound.Sweep.Rise.arrival.g a).sub (.set [0])) = true := by native_decide
theorem _root_.Smb.Level.Room.Risen.at_rest (h : Risen c) : AtRest c.p.ram := by
  have k (a : UInt16) (ha : a ∈ ([0x26, 0x27, 0x3EC, 0x3ED] : List UInt16)) : c.p.ram a = 0 := by
    simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 risen_cells a ha) (h.fits.glob a)
  exact ⟨k _ (by decide), k _ (by decide), k _ (by decide), k _ (by decide)⟩
theorem _root_.Smb.Level.Room.Risen.resting (h : Risen c) {s : Nat} (hs : s ≤ scores) (k : Score s c.p.ram) : Resting Score c.p.ram := ⟨s, .start h.at_rest hs, k⟩

/-- **At the pole they are at rest.** -/
theorem Resting.idle (h : Resting Score r) (far : near ≤ placeR r) (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) : Map.Known Home.idle r := by
  obtain ⟨n, h, _⟩ := h
  have p := (Wide.pace_place s w low).1
  obtain ⟨a, b, c, d⟩ := h.rest (show range.rim < pace r by have := before; unfold near at far this; omega)
  intro x hx
  simp only [Home.idle, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [VS.mem, a, b, c, d]

/-- **What is still asked for**: what a tick does to the blocks, to his place and to the frames that can still score. `Free` is what holds in front of it. -/
def Steady (Score : Nat → Ram → Prop) (Free : Plan.Core → Prop) : Prop := ∀ {c c' : Plan.Core} {m s : Nat}, Free c → Tick oneOne c m c' → Score s c.p.ram →
  ∃ s', Advance range pace s s' c.p.ram c'.p.ram ∧ Score s' c'.p.ram

theorem Resting.next {Free : Plan.Core → Prop} {m : Nat} (S : Steady Score Free) (f : Free c) (h : Resting Score c.p.ram) (t : Tick oneOne c m c') : Resting Score c'.p.ram := by
  obtain ⟨s, h, k⟩ := h
  obtain ⟨s', a, k'⟩ := S f t k
  exact ⟨s', h.next fits a, k'⟩

#print axioms Risen.resting
#print axioms Resting.idle
#print axioms Resting.next
end Smb.Level.Surface.Blocks

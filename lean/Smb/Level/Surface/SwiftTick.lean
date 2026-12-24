import Smb.Level.Surface.PerchHeights
import Smb.Level.Surface.CommonStart

/-!
# `Swift` and `Low` in normal control

`Swift`: only the jump with a run-up goes faster upwards than 4 pixels a frame, and with its own gravities. `Low`: who has not jumped, and rises fast, does not get above `$CE` = 8.

* `swift_tick`: a tick keeps `Swift`, wherever he is and whatever his size.
* It keeps `Low` too, unless he has just stomped an enemy (`Bounced`): then one has to know that enemies are low (`Low.stomped`: `$CE` at `$52` or more is enough).
* `Risen.swift`, `Risen.low`: at the exit pipe.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Steer (FitW Pulled Same Unseen Strides mem_dry late_tick)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Arcs (Went Bends Rise fast_up fast_same drop_same rises_wide hill_stride_wide went_by clear_wide)

variable {n : Nat} {r r' q e : Ram} {c : Plan.Core}

/-- His speed is that of a stomp. -/
def Bounced (r : Ram) : Prop := r 0x9F = 0xFC

/-- Behind a stomp with `$CE` at `$52` or more. -/
theorem Low.stomped (v : r 0x9F = 0xFC) (h : 0x5200 ≤ Arcs.drop r) : Low r := fun _ _ => by
  have := fast_up (q := r) (a := 0xFC) (.inl (by rw [v]; exact UInt8.le_refl _)) (by decide)
  rw [show (0xFC : UInt8).toNat = 252 from rfl] at this
  exact Arcs.Calm.of 1024 (by omega) (by omega) (by omega)

theorem Swift.went (h : Swift q) (G : Went n q e r') : Swift r' := by
  have he : Swift e := by
    obtain ⟨⟨_, _, k1, k2⟩, how⟩ := G.bends
    rcases how with ⟨_, v, _⟩ | ⟨_, v⟩
    · exact h.same fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact v
        · exact k1
        · exact k2
    · intro u l
      generalize e 0x9F = x at *
      exact absurd v (by bv_decide)
  rcases G.meets with a | ⟨S, _, _⟩
  · exact he.same fun i hi => a i (by revert i; decide)
  · intro _ l
    rw [S.up] at l; exact absurd l (by decide)

theorem Low.went (h : Low q) (G : Went n q e r') : Low r' ∨ Bounced r' := by
  have he : Low e := by
    obtain ⟨⟨k3, k4, k1, k2⟩, how⟩ := G.bends
    rcases how with ⟨y, v, f⟩ | ⟨_, v⟩
    · exact h.same (drop_same fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact k3
        · exact y
        · exact k4) (fast_same v f) k1 k2
    · intro _ u
      have := fast_up (q := e) (a := 0xFE) v (by decide)
      rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega
  rcases G.meets with a | ⟨S, early, seen⟩
  · exact .inl (he.same (drop_same fun i hi => a i (by revert i; decide)) (fast_same (a _ (by decide)) (a _ (by decide))) (a _ (by decide)) (a _ (by decide)))
  · exact .inr S.up

/-- What a tick does to the two. -/
structure Swifts (r r' : Ram) : Prop where
  swift : Swift r → Swift r'
  low : Low r → Low r' ∨ Bounced r'

theorem swift_body (hn : n ≤ 5000) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (K : High c.p.ram) (p : 0x28 ≤ (c.p.ram 0x70A).toNat) (pl : Pulled c.p.ram) (hi : placeR c.p.ram < 815232) :
    Thru late.spec [] c (late.Ran (fun r r' => r' 0x0E = 8 → Swifts r r') c.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  refine (hill_stride_wide h hf h2 m f e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, _, un⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ =>
      ⟨fun h => h.same fun i hi => k.same i (by revert i; decide), fun h => .inl (h.same (drop_same fun i hi => k.same i (by revert i; decide)) (fast_same (k.same _ (by decide)) (k.same _ (by decide)))
        (k.same _ (by decide)) (k.same _ (by decide)))⟩⟩
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c1.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  obtain ⟨R, _⟩ := rises_wide x f m e8 K
  have sm := x.steered.same
  have K' : High s := K.congr fun i hi => sm i (by revert i; decide)
  have one := went_by hn x (fun sc e8 b far => clear_wide f m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) S.quiet H un (by omega) (by omega)
  refine Thru.drop (one.mono fun c' R' => ⟨R'.here, R'.flags, R'.mem, R'.two, R'.same, fun k => ?_⟩)
  obtain ⟨e, G⟩ := R'.rel k
  refine ⟨fun h => ?_, fun h => (h.moves pl K p R).went G⟩
  have hs : Swift s := h.same fun i hi => sm i (by revert i; decide)
  exact (hs.moves (sm.dry (mem_dry m).1) (by rw [sm _ (by decide), e8]; decide) (f.falls sm) K' (airOf_congr fun i hi => x.moved.agree i (by revert i; decide))).went G

/-- **A tick in normal control keeps them**, left of pixel 3184.5. -/
theorem swift_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (K : High c.p.ram) (p : 0x28 ≤ (c.p.ram 0x70A).toNat)
    (pl : Pulled c.p.ram) (hi : placeR c.p.ram < 815232) : ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Swifts c.p.ram c'.p.ram := fun m c' t e8 =>
  ((late_tick E fun d h hf e => swift_body hn h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) (by rw [e]; exact S) (by rw [e]; exact f) (by rw [e]; exact H)
    (by rw [e]; exact K) (by rw [e]; exact p) (by rw [e]; exact pl) (by rw [e]; exact hi)).2 m c' t).2.ram.2 e8

/-- **At the exit pipe.** -/
theorem _root_.Smb.Level.Room.Risen.swift (h : Smb.Level.Room.Risen c) : Swift c.p.ram ∧ Low c.p.ram := by
  have v : c.p.ram 0x9F = 0 := h.is (by simp)
  refine ⟨fun u => absurd (v ▸ u) (by decide), fun _ u => ?_⟩
  have w : cat (c.p.ram 0x9F) (c.p.ram 0x433) < 0x8000 := by rw [v]; unfold cat; bv_decide
  unfold Arcs.fast at u; rw [Arcs.signed_dn w] at u; omega

#print axioms swift_tick
#print axioms Smb.Level.Room.Risen.swift
end Smb.Level.Surface.Perched

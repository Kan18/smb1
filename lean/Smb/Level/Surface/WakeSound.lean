import Smb.Level.Surface.HitHalf
import Smb.Level.Surface.StandWake

/-!
# The frame in which an injury ends, with any contact

`$0E` = `$A` and `$747` = `$C9`. Up to the enemies nothing is done to him (`to_foes`), and from there on it is a frame of normal control (`Hits.slots_hit`, `tail_hit`). So with the stomps' count `$791` at 0 he is `Sound`
behind it, or something has interrupted him; and his height cells are as they were, or he has stomped a goomba (`Waked`). Nothing is asked of where he is.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem wake_hurt : wakeOk 0xA 0xC9 = true := by native_decide

/-- His height, his vertical speed and `$1D`. -/
def heightC : List UInt16 := [0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D]
/-- **What the enemies may do to it**: nothing, or he has stomped one while he fell. -/
def Tossed (r r' : Ram) : Prop :=
  (∀ a ∈ heightC, r' a = r a) ∨ (∀ a ∈ heightC, a ≠ 0x9F → r' a = r a) ∧ r' 0x9F = 0xFC ∧ 1 ≤ r 0x9F ∧ r 0x9F < 0x80

/-- What such a frame does, if it is not paused. -/
structure Wakes (n : Nat) (r r' : Ram) : Prop where
  herd : Herd (n + 1) (n + 1) r'
  how : Hits.Out r' ∨ Falling.Sound r' ∧ Tossed r r'

theorem wake_sound {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (E : Entry late.Between c) (eA : c.p.ram 0x0E = 0xA) (e7 : c.p.ram 0x747 = 0xC9) (z : c.p.ram 0x70B = 0) (H : Herd n n c.p.ram)
    (a : Falling.Aloft c.p.ram) (calm : c.p.ram 0x791 = 0) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ ((∀ i ∈ allT, r i = c.p.ram i) ∨ Wakes n c.p.ram r)) c' := by
  refine late_tick (R := fun r r' => (∀ i ∈ allT, r' i = r i) ∨ Wakes n r r') E fun d h hf e => ?_
  rw [← e] at eA e7 z H a calm
  refine (to_foes wake_hurt h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) eA e7).bind fun c1 k => ?_
  rcases k with R | A
  · exact Thru.here R.here.bad (R.mem.quiet late_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
  have hv : ∀ i ∈ heightC, i ∈ wakeL := by native_decide
  have same : ∀ i ∈ heightC, c1.p.ram i = d.p.ram i := fun i hi => A.same i (hv i hi)
  have stomp : c1.p.ram 0x791 = 0 := (A.same 0x791 (by native_decide)).trans calm
  have zB : c1.p.ram 0x70B = 0 := (A.same 0x70B (by native_decide)).trans z
  have M : Falling.Midway c1.p.ram := ⟨a.kept (fun i hi => same i (by revert i; decide)) (.inl (same _ (by decide))), ⟨A.does, A.free, zB⟩, .inl stomp⟩
  refine (Thru.drop ((Hits.slots_hit hn hn A.here A.body (H.same fun i hi => A.same i (by revert i; native_decide)) A.does M.armed).bind fun _ g => Hits.tail_hit A.does zB g)).mono fun c2 R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (A.saved i hi), .inr ⟨R.rel.1, ?_⟩⟩
  rcases Hits.sound_of M R.rel.2 with s | o
  · refine .inr ⟨s, ?_⟩
    have toss {v : UInt8} (k : Hits.Stomped v c1.p.ram c2.p.ram) : Tossed d.p.ram c2.p.ram := by
      refine .inr ⟨fun i hi ne => (k.rest i ?_).trans (same i hi), k.up, by rw [← same 0x9F (by decide)]; exact k.down⟩
      revert i; decide
    rcases R.rel.2 with o | k | k | ⟨k, _⟩
    · exact absurd s.play.mode o.ne
    · exact .inl fun i hi => (k i (by revert i; decide)).trans (same i hi)
    · exact toss k
    · exact toss k
  · exact .inl o

#print axioms wake_sound
end Smb.Level.Surface.Steer

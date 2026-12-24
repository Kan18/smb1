import Smb.Level.Surface.UnitSteerTicksA
import Smb.Level.Surface.UnitSteerTicksB

/-! # The timers' loop for `late`, with the timers of his movement and collision, as a joint -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Room (lower lowerCases)

/-- The timers that are followed: the jump, his running, the push off a wall, the foot of the pole, the stomps. -/
def ticks : List UInt16 := [0x782, 0x783, 0x785, 0x789, 0x791]
theorem tick_table {a : UInt16} (h : a ∈ ticks) :
    late.casesOk (frameHints ++ "track " ++ hex a.toNat ++ "\n") 0x8100 0x8119 0xFC clockRanges (lowerCases a) = true := by
  rcases List.mem_append.1 (show a ∈ [(0x782 : UInt16), 0x783, 0x785] ++ [0x789, 0x791] from h) with h | h
  · exact List.all_eq_true.1 tick_tablesA a h
  · exact List.all_eq_true.1 tick_tablesB a h

/-- What the timers' loop does. -/
structure Ticked (r r' : Ram) : Prop where
  ticks : ∀ a ∈ ticks, r' a = lower (r a)
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

theorem tick_all {c : Plan.Core} (h : At 0x8100 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : late.Mem c.p.ram) : ∀ (l : List UInt16) (_ : ∀ a ∈ l, a ∈ ticks) (b : UInt16) (_ : b ∈ ticks),
    Thru late.spec (0x8119 :: V) c fun c' => late.Across 0x8119 0xFC clockRanges c.p.ram c' ∧ ∀ a ∈ b :: l, c'.p.ram a = lower (c.p.ram a) := by
  have one (a : UInt16) (ha : a ∈ ticks) : Thru late.spec (0x8119 :: V) c fun c' => late.Across 0x8119 0xFC clockRanges c.p.ram c' ∧ c'.p.ram a = lower (c.p.ram a) :=
    (Area.casesAt (tick_table ha) (List.mem_map.2 ⟨c.p.ram a, Play.mem_allBytes _, rfl⟩) h hf
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) m).mono fun c' ⟨q, k⟩ => ⟨q, by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl)⟩
  intro l
  induction l with
  | nil => exact fun _ b hb => (one b hb).mono fun c' ⟨q, k⟩ => ⟨q, fun a ha => by rw [List.mem_singleton.1 ha]; exact k⟩
  | cons d l ih =>
    intro hl b hb
    refine ((one b hb).both (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) d (hl d List.mem_cons_self)) List.mem_cons_self
      (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono ?_
    rintro c' ⟨⟨q, k⟩, _, k'⟩
    exact ⟨q, fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ k) (k' a)⟩

def tickJ : Joint late where
  cut := timersCut
  eff := Ticked
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have all := tick_all ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p)) f.mem
      (ticks.drop 1) (fun a ha => List.mem_of_mem_drop ha) 0x782 (by decide)
    refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨q, k⟩
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨k, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩

#print axioms tickJ
end Smb.Level.Surface.Steer

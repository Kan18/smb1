import Smb.Level.Play.Clock
import Smb.Level.Surface.Near
import Smb.Level.Surface.Walk

/-!
# The game timer on 1-1's surface

`Area.clock_runs` for states that fit `near`. There `$0E` is never 0 or 5 and the star flag's task `$746` is 0, so what a state
needs beside `near` is that the digits are digits, the amounts to add are 0, and the slots `$30` to `$32` are below `$30`, and `$787` at most 24.
`surface_ticking` and `surface_up` are for any area that passes `surfaceOk`, as `near` and `walk` do.
-/
namespace Smb.Level.Surface
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem near_fits : near.fitsClock = true := by native_decide
theorem near_tasks : ((gAt near.G 0x0E).mem 0 || (gAt near.G 0x0E).mem 5) = false := by native_decide

theorem near_star : (gAt near.G 0x746).sub (.set [0]) = true := by native_decide

theorem near_flag {r : Ram} (m : near.Mem r) : r 0x746 = 0 := by
  simpa [VS.mem] using VS.sub_sound near_star (m.glob 0x746)

theorem near_task {r : Ram} (m : near.Mem r) : r 0x0E ≠ 0 ∧ r 0x0E ≠ 5 := by
  have h := near_tasks
  rw [Bool.or_eq_false_iff] at h
  have g := m.glob 0x0E
  exact ⟨fun e => by (rw [e, h.1] at g; cases g), fun e => by (rw [e, h.2] at g; cases g)⟩

theorem near_timer {r : Ram} (m : near.Mem r) (d : Decimal r) (z : Clear r) (s : ∀ a ∈ slots, r a < 0x30) (h : r 0x787 ≤ 0x18) :
    Timer r := ⟨⟨d, z, s, (near_task m).1⟩, h⟩

/-- **The game timer in a frame that starts in `near`.** -/
theorem near_clock {c : Plan.Core} (he : Entry near.Between c) (t : Timer c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) :
    Timer c'.p.ram ∧ c'.p.ram 0x746 = 0 ∧ count c.p.ram ≤ count c'.p.ram + 1 ∧
      24 * count c.p.ram + (c.p.ram 0x787).toNat ≤ 24 * count c'.p.ram + (c'.p.ram 0x787).toNat + 1 :=
  Area.clock_runs near_fits he t (near_flag he.ram.mem) (near_task he.ram.mem).2 (tick_of main_spec tick) play

/-- The same, for an induction over frames: `L` frames were left `q` frames ago. -/
theorem near_ticking {L q : Nat} {c : Plan.Core} (he : Entry near.Between c) (p : Ticking L q c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : Ticking L (q + 1) c'.p.ram :=
  Area.clock_ticking near_fits he p (near_task he.ram.mem).2 (tick_of main_spec tick) play

/-- The time-up flag `$759` stays 0 while there is something left on the timer. -/
theorem near_up {c : Plan.Core} (he : Entry near.Between c) (t : Timer c.p.ram) (hc : 1 ≤ count c.p.ram) (hu : c.p.ram 0x759 = 0)
    {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x759 = 0 :=
  Area.clock_up near_fits he t (near_flag he.ram.mem) (near_task he.ram.mem).2 hc hu (tick_of main_spec tick) play

/-- `A` fits the clock's area, `$746` is 0 in it, and `$0E` is not 5. -/
def surfaceOk (A : Area) : Bool := A.fitsClock && (gAt A.G 0x746).sub (.set [0]) && !(gAt A.G 0x0E).mem 5

theorem surface_facts {A : Area} (h : surfaceOk A = true) {r : Ram} (m : A.Mem r) : A.fitsClock = true ∧ r 0x746 = 0 ∧ r 0x0E ≠ 5 := by
  simp only [surfaceOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, by simpa [VS.mem] using VS.sub_sound h.1.2 (m.glob 0x746),
    fun e => by have g := m.glob 0x0E; rw [e, h.2] at g; cases g⟩

theorem surface_ticking {A : Area} (h : surfaceOk A = true) {L q : Nat} {c : Plan.Core} (he : Entry A.Between c) (p : Ticking L q c.p.ram)
    {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : Ticking L (q + 1) c'.p.ram :=
  have f := surface_facts h he.ram.mem
  Area.clock_ticking f.1 he p f.2.2 (tick_of main_spec tick) play

theorem surface_up {A : Area} (h : surfaceOk A = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    (hc : 1 ≤ count c.p.ram) (hu : c.p.ram 0x759 = 0) {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c')
    (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x759 = 0 :=
  have f := surface_facts h he.ram.mem
  Area.clock_up f.1 he t f.2.1 f.2.2 hc hu (tick_of main_spec tick) play

theorem surface_other {A : Area} (h : surfaceOk A = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x762 = c.p.ram 0x762 :=
  have f := surface_facts h he.ram.mem
  Area.clock_other f.1 he t f.2.1 f.2.2 (tick_of main_spec tick) play

theorem walk_surface : surfaceOk walk = true := by native_decide

theorem walk_ticking {L q : Nat} {c : Plan.Core} (he : Entry walk.Between c) (p : Ticking L q c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : Ticking L (q + 1) c'.p.ram :=
  surface_ticking walk_surface he p tick play

theorem walk_up {c : Plan.Core} (he : Entry walk.Between c) (t : Timer c.p.ram) (hc : 1 ≤ count c.p.ram) (hu : c.p.ram 0x759 = 0)
    {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x759 = 0 :=
  surface_up walk_surface he t hc hu tick play

#print axioms near_ticking
#print axioms walk_ticking
#print axioms walk_up
#print axioms near_clock
end Smb.Level.Surface

import Smb.Level.Surface.PerchTick
import Smb.Level.Play.AcheLies

/-!
# The frame in which the change of size begins

`Area.lies_late`: behind a frame in which he lies, `Late` holds, if it did before: from `$747` = `$F1` on the change of size begins (`$70B` = 1, `$70D` = 0). The check is `beginA_ok` of `ShrinkPhase.lean`.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Fall
open Smb.Level.Play.Idle Smb.Level.Play.Shrink

/-- It has just begun. -/
def Begins (r r' : Ram) : Prop := Paused r r' ∨ r' 0x747 = 0xF0 ∧ Late r'

theorem begins_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (eA : c.p.ram 0x0E = 0xA) (z : c.p.ram 0x70B = 0) (v : c.p.ram 0x747 = 0xF1)
    (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) : Thru passing.spec [] c (passing.Ran Begins c.p.ram) := by
  have at_ {p y : Ram} (f : Front c.p.ram p) (k : growM.Still p y) : y 0x747 = 0xF0 := by
    rw [k.1 0x747 (by decide), f.count, v]; decide
  refine (to_ends beginA_ok (by decide) (by decide) h hf h2 mem (fun d hd => ?_) fun p y f k cl => ?_).mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  · simp only [onceC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, eA]
    · simp [VS.mem, v]
    · simp [VS.mem, z]
  · have e7 := at_ f k
    refine ⟨?_, .inr (by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])), ?_, ?_, ?_, ?_⟩
    · rw [k.1 0x0E (by decide), f.same 0x0E (by decide) (by decide) (by decide), eA]; decide
    · rw [e7]; decide
    · rw [e7]; decide
    · rw [k.1 0x746 (by decide), f.same 0x746 (by decide) (by decide) (by decide)]; exact h0
    · rw [k.1 0x7F8 (by decide), f.same 0x7F8 (by decide) (by decide) (by decide)]; exact h1
  · rcases R.rel with q | ⟨p, y, f, k, cl, e⟩
    · exact .inl q
    have yB : y 0x70B = 1 := by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])
    have yD : y 0x70D = 0 := by simpa [VS.mem] using cl (0x70D, .set [0]) (by simp [beginC])
    have r7 : c'.p.ram 0x747 = 0xF0 := (e.same 0x747 (by decide)).trans (at_ f k)
    have r9 : c'.p.ram 0x09 = y 0x09 := e.same 0x09 (by decide)
    have pic := e.pic
    unfold Shrink.Pic at pic
    rw [yB, yD] at pic
    refine .inr ⟨r7, .inr (.inl ?_)⟩
    rw [r7, r9]
    rcases pic with ⟨a, _⟩ | ⟨_, _, b, d⟩ | ⟨_, k, ⟨_, d, b⟩ | ⟨a, _⟩⟩
    · exact absurd a (by decide)
    · refine ⟨b, ?_⟩
      have : (y 0x09 &&& 3).toNat ≤ 3 := UInt8.le_iff_toNat_le.1 (show y 0x09 &&& 3 ≤ 3 by generalize y 0x09 = u; bv_decide)
      rw [d, show (0 : UInt8).toNat = 0 from rfl, show (0xF0 : UInt8).toNat = 240 from rfl]; omega
    · exact ⟨b, by rw [d, k]; decide⟩
    · exact absurd a (by decide)

/-- **A frame in which he lies**, `$747` = `$F1`, in any area that fits `clock`. -/
theorem _root_.Smb.Level.Play.Area.lies_begins {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (eA : c.p.ram 0x0E = 0xA) (z : c.p.ram 0x70B = 0) (v : c.p.ram 0x747 = 0xF1) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ Begins c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  passing_tick e fun _ h hf er => begins_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ eA) (er ▸ z) (er ▸ v) (er ▸ h0) (er ▸ hundred t.digits h100)

/-- **`Late` behind any frame in which he lies.** `down`: `$747` as `Stood` has it. -/
theorem _root_.Smb.Level.Play.Area.lies_late {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (eA : c.p.ram 0x0E = 0xA) (z : c.p.ram 0x70B = 0) (lo : 0xF1 ≤ c.p.ram 0x747) :
    ∀ n c', Tick oneOne c n c' → c'.p.ram 0x747 = c.p.ram 0x747 ∨ c'.p.ram 0x747 = c.p.ram 0x747 - 1 → Late c'.p.ram := by
  intro n c' y down
  have lo' := UInt8.le_iff_toNat_le.1 lo
  rw [show (0xF1 : UInt8).toNat = 241 from rfl] at lo'
  rcases down with e | e
  · exact .inl (by rw [e]; exact lo')
  by_cases v : c.p.ram 0x747 = 0xF1
  · rcases ((Area.lies_begins hA he t h0 h100 eA z v).2 n c' y).2.ram.2 with q | q
    · exact .inl (by rw [q 0x747 (by decide)]; exact lo')
    · exact q.2
  · refine .inl ?_
    have ne : (c.p.ram 0x747).toNat ≠ 241 := fun k => v (UInt8.toNat_inj.1 k)
    rw [e, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), show (1 : UInt8).toNat = 1 from rfl]; omega

#print axioms Smb.Level.Play.Area.lies_late
end Smb.Level.Surface.Perched

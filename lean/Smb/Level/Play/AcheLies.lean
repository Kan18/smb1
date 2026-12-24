import Smb.Level.Play.ShrinkCount

/-!
# A hurt Mario before his routine runs: where he was drawn

`$0E` = `$A`, `$747` at `$F1` or more, `$70B` = 0. `Area.lies_seen`: the frame is paused, or `$755` is his distance from the screen's left edge behind it, or as it was in an odd frame, where he is not drawn.
The checks are those of `ShrinkPhase.lean`. That he does not move is `Area.frozen` (`Stand.lean`).
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
namespace Ache
open Smb.Level.Play.Idle Shrink

/-- What the drawing does. -/
def Looked (r r' : Ram) : Prop := Paused r r' ∨ r' 9 = r 9 + 1 ∧ (r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ r' 9 &&& 1 = 1)

theorem looked_of {m : Follow} (hm : ∀ i ∈ ([9, 0x755, 0x86, 0x71C] : List UInt16), i ∈ m.held) {r p y r' : Ram} (f : Front r p) (k : m.Still p y) (e : Shrink.Ends y r') : Looked r r' := by
  have same : ∀ i ∈ ([9, 0x86, 0x71C] : List UInt16), i ∈ endL := by decide
  have nine : r' 9 = y 9 := e.same 9 (by decide)
  have y9 : y 9 = r 9 + 1 := (k.1 9 (hm _ (by simp))).trans f.turn
  refine .inr ⟨nine.trans y9, ?_⟩
  have s := e.sees
  unfold Sees at s
  rw [← e.same 0x86 (by decide), ← e.same 0x71C (by decide), ← nine] at s
  exact s.imp id fun ⟨a, b⟩ => ⟨b.trans ((k.1 0x755 (hm _ (by simp))).trans (f.same _ (by decide) (by decide) (by decide))), a⟩

theorem lies_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (eA : c.p.ram 0x0E = 0xA) (z : c.p.ram 0x70B = 0) (lo : 0xF1 ≤ c.p.ram 0x747)
    (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) : Thru passing.spec [] c (passing.Ran Looked c.p.ram) := by
  have lo := UInt8.le_iff_toNat_le.1 lo
  have hi := (c.p.ram 0x747).toNat_lt
  simp only [show (0xF1 : UInt8).toNat = 241 from rfl] at lo
  have sleeps {m : Follow} {l : Cells} (hm : ∀ i ∈ ([0x0E, 0x747, 0x746, 0x7F8] : List UInt16), i ∈ m.held)
      (size : ∀ p y, Front c.p.ram p → m.Still p y → (∀ d ∈ l, d.2.mem (y d.1) = true) → y 0x70B = 0 ∨ y 0x70B = 1) :
      ∀ p y, Front c.p.ram p → m.Still p y → (∀ d ∈ l, d.2.mem (y d.1) = true) → Sleeps y := fun p y f k cl => by
    have n := f.nat
    refine ⟨?_, size p y f k cl, ?_, ?_, ?_, ?_⟩
    · rw [k.1 0x0E (hm _ (by simp)), f.same 0x0E (by decide) (by decide) (by decide), eA]; decide
    · rw [k.1 0x747 (hm _ (by simp))]; exact UInt8.le_iff_toNat_le.2 (show 193 ≤ _ by omega)
    · rw [k.1 0x747 (hm _ (by simp))]; exact UInt8.le_iff_toNat_le.2 (show _ ≤ 254 by omega)
    · rw [k.1 0x746 (hm _ (by simp)), f.same 0x746 (by decide) (by decide) (by decide)]; exact h0
    · rw [k.1 0x7F8 (hm _ (by simp)), f.same 0x7F8 (by decide) (by decide) (by decide)]; exact h1
  by_cases first : (c.p.ram 0x747).toNat = 241
  · have v : c.p.ram 0x747 = 0xF1 := UInt8.toNat_inj.1 first
    refine (to_ends beginA_ok (by decide) (by decide) h hf h2 mem (fun d hd => ?_) (sleeps (by decide) fun p y f k cl => .inr (by simpa [VS.mem] using cl (0x70B, .set [1]) (by simp [beginC])))).mono fun c' R =>
      ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    · simp only [onceC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simp [Idle.early, VS.mem, h0]
      · simp [VS.mem, eA]
      · simp [VS.mem, v]
      · simp [VS.mem, z]
    · rcases R.rel with q | ⟨p, y, f, k, _, e⟩
      · exact .inl q
      · exact looked_of (by decide) f k e
  · refine (to_ends stayA_ok (by decide) (by decide) h hf h2 mem (fun d hd => ?_)
      (sleeps (by decide) fun p y f k _ => .inl (by rw [k.1 0x70B (by decide), f.same 0x70B (by decide) (by decide) (by decide)]; exact z))).mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    · simp only [stayAC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simp [Idle.early, VS.mem, h0]
      · simp [VS.mem, eA]
      · exact mem_bytes.2 (within_iff.2 ⟨by show 242 ≤ (c.p.ram 0x747).toNat; omega, by show (c.p.ram 0x747).toNat ≤ 255; omega⟩)
      · simp [VS.mem, z]
    · rcases R.rel with q | ⟨p, y, f, k, _, e⟩
      · exact .inl q
      · exact looked_of (by decide) f k e

end Ache
open Ache Shrink Idle

/-- **Where he was drawn**, in a frame in which he is hurt and lies, in any area that fits `clock`. -/
theorem Area.lies_seen {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (eA : c.p.ram 0x0E = 0xA) (z : c.p.ram 0x70B = 0) (lo : 0xF1 ≤ c.p.ram 0x747) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ Looked c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  passing_tick e fun _ h hf er => lies_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ eA) (er ▸ z) (er ▸ lo) (er ▸ h0) (er ▸ hundred t.digits h100)

#print axioms Area.lies_seen
end Smb.Level.Play

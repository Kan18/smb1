import Smb.Level.Play.DueFrame

/-!
# The loader's cut for the two parts of a level

Up to the end of the object list (`$72C` = `$62`) the area's own check of the loader says what a task does (`Ticked`). Behind it that check says nothing.
`Area.late A cs` is `A` with entries of the loader for the cases `cs` only; if its loader passes with `listEnd` = `$FF`, a task is known in these cases too.
Its memory condition is the one of `A`, so its cut is one for `A` (`Joint.back`), and no frame has to be checked again.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def Area.late (A : Area) (cs : List Cells) : Area :=
  { A with listEnd := 0xFF, lastCol := 0, ext := A.ext.map fun q => { q with entries := q.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } } }

variable {A : Area} {cs : List Cells}

theorem late_ext : (A.late cs).ext[0]! = { A.ext[0]! with entries := (A.late cs).ext[0]!.entries } := by
  simp only [Area.late, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases A.ext[0]? <;> rfl

theorem late_cut : loadCut0 (A.late cs).G (A.late cs).ext[0]! = loadCut0 A.G A.ext[0]! := by rw [late_ext]; rfl

theorem late_mem {r : Ram} : (A.late cs).Mem r ↔ A.Mem r := ⟨fun m => ⟨m.base, m.glob, m.rel⟩, fun m => ⟨m.base, m.glob, m.rel⟩⟩
theorem late_fit {x : Box} {c : Plan.Core} : (A.late cs).Fit x c ↔ A.Fit x c :=
  ⟨fun f => ⟨f.code, f.ctrl, f.hold, late_mem.1 f.mem⟩, fun f => ⟨f.code, f.ctrl, f.hold, late_mem.2 f.mem⟩⟩

theorem late_entries {e : Box} : e ∈ (A.late cs).ext[0]!.entries ↔ ∃ x ∈ A.ext[0]!.entries, ∃ c ∈ cs, e = { x with cells := sorted (x.cells ++ c) } := by
  have h : (A.late cs).ext[0]!.entries = A.ext[0]!.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } := by
    simp only [Area.late, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases A.ext[0]? <;> rfl
  rw [h]
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨x, hx, c, hc, e⟩ => ⟨x, hx, c, hc, e.symm⟩, fun ⟨x, hx, c, hc, e⟩ => ⟨x, hx, c, hc, e.symm⟩⟩

/-- The loader's proof, put together from the cases. -/
theorem late_loads (h : ∀ c ∈ cs, (A.late [c]).Loads) : (A.late cs).Loads := by
  intro c code off b rel ⟨e, he, hold⟩
  obtain ⟨x, hx, d, hd, rfl⟩ := late_entries.1 he
  have l := h d hd c code off b
  rw [late_ext] at rel hold ⊢
  rw [late_ext] at l
  exact l rel ⟨_, late_entries.2 ⟨x, hx, d, List.mem_singleton.2 rfl, rfl⟩, hold⟩

/-- A cut for `A.late cs` is one for `A`. -/
def Joint.back (j : Joint (A.late cs)) : Joint A where
  cut := j.cut
  eff := j.eff
  need := j.need
  sound h p f n := by
    have := j.sound h p (late_fit.2 f) n
    exact Thru.mono (S := A.spec) this fun _ h => ⟨h.1.imp fun _ g => ⟨g.1, late_fit.1 g.2⟩, h.2⟩

/-- Two proofs for one cut. -/
def Joint.either (j j' : Joint A) (h : j'.cut = j.cut) : Joint A where
  cut := j.cut
  eff r r' := A.Mem r ∧ (j.need r ∧ j.eff r r' ∨ j'.need r ∧ j'.eff r r')
  need r := j.need r ∨ j'.need r
  sound hp p f n := by
    rcases n with n | n
    · exact (j.sound hp p f n).mono fun _ h => ⟨h.1, ⟨f.mem, .inl ⟨n, h.2.1⟩⟩, h.2.2⟩
    · have := j'.sound (by rw [h]; exact hp) (by rw [h]; exact p) f n
      rw [h] at this
      exact this.mono fun _ h => ⟨h.1, ⟨f.mem, .inr ⟨n, h.2.1⟩⟩, h.2.2⟩

/-- Before the end of the list, `$62`, which comes in column 202 or behind it. -/
theorem Tasked.early {r r' : Ram} (h : Tasked 0x62 202 r r') (n : r 0x72C ≠ 0x62) (f : r 0x72C ≠ 0xFF) : Served r r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨t1, t2, t3, t4⟩ := h3 n
  exact ⟨h1, h2, fun _ => ⟨t1, t2, t3, fun _ => Nat.zero_le _⟩, t4, f, h4⟩
/-- Behind it. -/
theorem Tasked.late {r r' : Ram} (h : Tasked 0xFF 0 r r') (n : 202 ≤ column r) (f : r 0x72C ≠ 0xFF) : Served r r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t3 := (h3 f).2.2.1
  exact ⟨h1, h2, h3, fun _ => by rw [t3]; omega, f, h4⟩

/-- Column `c` and `t` tasks left, behind the end of the list. -/
def afterCells (c t : Nat) : Cells := [(0x71F, .set [t.toUInt8]), (0x725, .set [(c / 16).toUInt8]), (0x726, .set [(c % 16).toUInt8]), (0x72C, .set [0x62])]

theorem late_known {r : Ram} (h : r 0x72C = 0x62) (hx : (r 0x726).toNat < 16) : ∀ d ∈ afterCells (column r) (r 0x71F).toNat, d.2.mem (r d.1) = true := by
  have e1 : column r / 16 = (r 0x725).toNat := by unfold column; omega
  have e2 : column r % 16 = (r 0x726).toNat := by unfold column; omega
  intro d hd
  simp only [afterCells, e1, e2, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp [VS.mem, h]

#print axioms Joint.back
end Smb.Level.Play

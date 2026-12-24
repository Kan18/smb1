import Smb.Level.Play.EndingFrames

/-!
# A lower bound for the ending of 1-1

`Untouched r`: Mario is short of the flagpole. **`ending_leg`**: from such a state of play in the main area, with `q` frames gone and
`count` left on the game timer, `q` + `count` at least 1770, the level is not left before frame 1910. Until then every handler run goes
well, and play lasts until a death or a change of area. Nothing is said of Mario's place.

`Area.ending_leg` is the same for any area that fits `clock`, 1-1's surface before the flagpole (`near`) among them, and
`Area.untouched_next` keeps `Untouched` from frame to frame until Mario touches the pole.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- Slot `k` holds the star flag that the level loader made with the castle, and no other slot holds one. -/
structure Flying (k : Slot) (r : Ram) : Prop where
  star : r (idOf k) = 0x31
  on : r (onOf k) = 1
  top : r (topOf k) = 0x90
  others : ∀ j, j ≠ k → (tame j).mem (r (idOf j)) = true
  /-- The castle is the last object of the area, and it is read. -/
  castle : r 0x72C = 0x62 ∧ r 0x72F = 0x60 ∧ (r 0x732 = 0 ∨ r 0x732 = 1 ∨ r 0x732 = 0xFF)

/-- The flagpole has not been touched. -/
structure Untouched (r : Ram) : Prop where
  timer : Timer r
  task : r 0x746 = 0
  slots : (∀ j, (tame j).mem (r (idOf j)) = true) ∨ ∃ k, Flying k r

theorem Untouched.stage {r : Ram} (u : Untouched r) (q : Nat) : Stage q r := by
  rcases u.slots with h | ⟨k, h⟩
  · refine .early (Fit.append (Fit.append ?_ (.cons (by simp [VS.mem, u.task]) .nil)) no_busy)
    intro d hd
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
    exact h j
  · refine .walk k (before_of ?_ ?_ h.star h.on (by simp [u.task]) no_busy) h.top
    · intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
      exact h.others j (by simpa using (List.mem_filter.1 hj).2)
    · obtain ⟨a, b, c⟩ := h.castle
      exact .cons (by simp [VS.mem, a]) (.cons (by simp [VS.mem, b]) (.cons (by simpa [VS.mem] using c) .nil))

theorem Stage.untouched {q : Nat} {r : Ram} (s : Stage q r) (t : Timer r) (h0 : r 0x746 = 0) : Untouched r := by
  have flag {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) (top : r (topOf k) = 0x90) : Untouched r := by
    obtain ⟨a, b, c, d, _, _⟩ := tail_of_before h
    refine ⟨t, h0, .inr ⟨k, c, d, top, fun j hj => a (idOf j, tame j) (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hj⟩, rfl⟩), ?_, ?_, ?_⟩⟩
    · simpa [VS.mem] using b (0x72C, .set [0x62]) (by simp [castle])
    · simpa [VS.mem] using b (0x72F, .set [0x60]) (by simp [castle])
    · simpa [VS.mem] using b (0x732, .set [0, 1, 0xFF]) (by simp [castle])
  have none (h : Fit allTame r) : Untouched r := ⟨t, h0, .inl fun j => h (idOf j, tame j) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)⟩
  have no {k : Slot} {d : EndKind} {v : UInt8} (h : Fit (before k d [v]) r) (hv : v ≠ 0) : False := by
    have := (tail_of_before h).2.2.2.2.1
    rw [h0, List.mem_singleton] at this; exact hv this.symm
  rcases s with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact none h.left.left
  · exact none h.left.left
  · exact none h.left.left.left
  · exact flag h top
  · exact flag h top
  · exact (no h (by decide)).elim
  · exact (no h (by decide)).elim
  · exact (no h (by decide)).elim

section
variable {A : Area}

theorem Area.ending_entry (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) : Entry passing.Between c := by
  have e := Area.clock_entry hA he t
  exact { e with ram := ⟨passing_mem.2 e.ram.mem, e.ram.two, e.ram.decimal⟩ }

theorem Area.ending_off (hA : A.fitsClock = true) {c : Plan.Core} (e : Entry passing.Off c) : Entry A.Off c := by
  simp only [Area.fitsClock, Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨hw, hv⟩, _⟩, _⟩ := hA
  have l := e.ram.late
  exact { e with ram := ⟨⟨l.world.trans hw.symm, l.level.trans hv.symm, l.ctrl, l.bufs, l.empty, l.task, l.mode⟩, e.ram.decimal⟩ }

/-- **`Untouched` lasts** while `$0E` is not 5 or 6. -/
theorem Area.untouched_next (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (u : Untouched c.p.ram) (hb : ¬ Busy c.p.ram)
    {n : Nat} {c' : Plan.Core} (t : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) : Untouched c'.p.ram := by
  have e := Area.ending_entry hA he u.timer.toTimed
  have x := Area.clock_runs hA he u.timer u.task (fun h => hb (.inl h)) (tick_of main_spec t) play
  -- the frame number does not matter, so take one at which the total is right with nothing on the timer
  obtain ⟨_, ⟨E, _⟩ | o⟩ := (ending_checked.next (q := 1770) (by decide) ⟨e, fun _ => u.timer.clock, by omega, u.stage _⟩).2 n c' t
  · exact (E (by decide)).stage.untouched x.1 x.2.1
  · exact (o.ram.task_ne play).elim

/-- **The ending of 1-1 is not over before frame 1910**, from any state before the flagpole in an area that fits `clock`. -/
theorem Area.ending_leg (hA : A.fitsClock = true) :
    Leg oneOne 1910 (fun q c => Entry A.Between c ∧ Untouched c.p.ram ∧ 1770 ≤ q + count c.p.ram) (fun _ c => Entry A.Off c) := by
  refine Leg.of_inv Ending (fun q c ⟨he, u, h⟩ => ⟨Area.ending_entry hA he u.timer.toTimed, fun _ => u.timer.clock, h, u.stage q⟩)
    (fun q c hq E => (ending_checked.next hq E).1) fun q c n c' hq E t hT => ?_
  obtain ⟨rfl, ⟨k, _⟩ | o⟩ := (ending_checked.next hq E).2 n c' t
  · exact .inl (k hT)
  · exact .inr (Area.ending_off hA o)

end

/-- **1-1's ending, from its main area.** -/
theorem ending_leg : Leg oneOne 1910 (fun q c => Entry main.Between c ∧ Untouched c.p.ram ∧ 1770 ≤ q + count c.p.ram)
    (fun _ c => Entry main.Off c) := Area.ending_leg main_fits

#print axioms ending_leg
#print axioms Area.untouched_next
end Smb.Level.Play

import Smb.Level.Room.PhaseTick

/-!
# The check for `$77F` in the bonus room

One run of the handler with `$747` at 0: either `$77F` moves, or nothing of what the search looks at changes (the game is paused). The cells of `heldCells` stay up to
`$8100`, where the timers go down; a paused run never gets there. Behind `$811B` only `$77F` and `$09` are followed.
-/
namespace Smb.Level.Room
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem phaseRoom_stays (c : Plan.Core) : ¬ phaseRoom.Exits c := Area.no_exit rfl c

section
attribute [local irreducible] keptRoom
theorem phase_entry {c : Plan.Core} (e : Entry keptRoom.Between c) : Entry phaseRoom.Between c :=
  { e with ram := ⟨⟨e.ram.mem.base, e.ram.mem.glob, e.ram.mem.rel⟩, e.ram.two, e.ram.decimal⟩ }
end

theorem room_needs (r : Ram) : Needs heldWatch roomJoints r := Needs.trivial (fun j hj r => by
  simp only [roomJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> trivial) _

section
attribute [local irreducible] phaseRoom roomTick heldWatch
theorem tick_trail {c : Plan.Core} (he : Entry phaseRoom.Between c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x747 = 0) {n : Nat} {c' : Plan.Core}
    (t : Tick phaseRoom.spec c n c') (play : c'.p.ram 0x772 = 3) : Trail heldWatch (effsOf roomJoints) c.p.ram c'.p.ram := by
  have h := (Area.handler (js := roomJoints) tick_start tick_frame (fun i hi => absurd hi (by rw [phaseRoom_ext]; omega)) he
    (fun d hd => by
      simp only [tickState, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem, e8]
      · simp [VS.mem, z]) (phaseRoom_stays c) (room_needs _)).2 n c' t
  rcases h.2.ram with ⟨_, t⟩ | o
  · exact t
  · exact (o.task_ne play).elim
end

theorem held_solo : heldWatch.solo = false := rfl
theorem held_two : ∀ a ∈ ([0x77F, 0x09] : List UInt16), a ∈ heldWatch.held := by native_decide
theorem held_paused {r r' : Ram} (h : heldWatch.Still r r') : followedHead.Still r r' :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), fun _ h => absurd h List.not_mem_nil⟩

/-- **One run of the handler in the room** moves `$77F`, or it is paused. -/
theorem kept_phase {c : Plan.Core} (he : Entry keptRoom.Between c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14)
    {n : Nat} {c' : Plan.Core} (t : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) :
    (c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∨ c'.p.ram 0x77F = c.p.ram 0x77F ∧ followedHead.Still c.p.ram c'.p.ram) := by
  have k := phase_entry he
  rw [← phaseRoom_spec] at t
  have rest {a : Ram} (s : heldWatch.Still c.p.ram a) (t : Trail heldWatch (effsOf (roomJoints.drop 1)) a c'.p.ram) :
      (c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∨ c'.p.ram 0x77F = c.p.ram 0x77F ∧ followedHead.Still c.p.ram c'.p.ram) := by
    rcases t with t | ⟨a, b, s', e, t⟩
    · rw [held_solo] at t
      have k := s.trans t
      exact .inr ⟨k.1 _ (held_two _ (by decide)), held_paused k⟩
    · have k := s.trans s'
      obtain ⟨x, e1, e2⟩ : ∃ x, Phasing a x ∧ Counted x b := e
      refine .inl ?_
      rw [t.1 _ (by decide), e2.2 _ (by decide), e1.phase, k.1 _ (held_two _ (by decide)), phaseTick_eq small]
  rcases tick_trail k e8 z t play with t | ⟨a, b, s, e, t⟩
  · rw [held_solo] at t; exact rest (Follow.Still.refl _ _) t
  · have e : b = a := e
    subst e; exact rest s t

#print axioms kept_phase
end Smb.Level.Room

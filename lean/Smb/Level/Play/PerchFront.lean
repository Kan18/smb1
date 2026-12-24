import Smb.Level.Play.Ache
import Smb.Level.Room.CalmDown

/-!
# A frame in which he is hurt and his routine runs: up to the collision, with the block buffer

`front` (`ShrinkEnds`) and `runs_piece` (`Ache`) with the cells `$500` to `$69F` followed as well: `front_map`, `runs_map`. What the tiles near him are in front of the frame, they are at the collision.

`Thru.both_ends`: two things proved of the rest of the same frame hold together, as both are about its first visit to `$8178`. `tiled` is that for the collision: `P` is what is known behind it from the tiles, and
`behind_shove` says the rest. Nothing here is about one level.
-/
namespace Smb.Level

/-- Runs that end at `$8178` end at their first visit there. -/
theorem Thru.both_ends {S : Spec} {c : Plan.Core} {Q R : Plan.Core → Prop} (h : Thru S [] c Q) (h' : Thru S [] c R) (hq : ∀ c', Q c' → c'.p.regs.pc = 0x8178)
    (hr : ∀ c', R c' → c'.p.regs.pc = 0x8178) : Thru S [] c fun c' => Q c' ∧ R c' := by
  have up {Q : Plan.Core → Prop} (h : Thru S [] c Q) : Thru S [0x8178] c Q := fun δ _ t e k hk => by
    have lift {j : Nat} (s : Sound S [] t j) : Sound S [0x8178] t j :=
      ⟨s.bad, s.quiet, s.good, fun i hi => ⟨(s.before i hi).1, (s.before i hi).2.1, fun m => (s.before i hi).1 (List.mem_singleton.1 m)⟩⟩
    exact (h δ t e k hk).imp (fun ⟨s, a⟩ => ⟨lift s, a⟩) fun ⟨m, hm, s, q⟩ => ⟨m, hm, lift s, q⟩
  exact ((up h).both (up h') (List.mem_singleton.2 rfl) hq hr).mono_avoid fun _ ha => absurd ha List.not_mem_nil

namespace Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
namespace Mapped
open Smb.Level.Play.Idle Shrink Ache

/-! ## What is followed -/

/-- The block buffer, both halves. -/
def blocks : List UInt16 := (List.range 0x1A0).map fun i => (0x500 + i).toUInt16
def idleB : Follow := { held := idleM.held ++ blocks }
def stillB : Follow := { held := still ++ blocks }
def frontBs : List (Station passing) := [(.must, pauseJoint passing passing_limits, idleB), (.gate, ticking, stillB)]

theorem startB_ok : passing.startOk idleB.held = true := by native_decide
theorem gateB_ok : passing.tripOk goingHints (some (0x80F0, [gateBox []])) none idleB [] [startBox []] [] = true := by native_decide
theorem frontB_ok : passing.tripOk goingHints (some (0xB0E9, [Shrink.box 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC)])) none idleB (cuts2 frontBs) [gateBox (Idle.early :: shrinkC [0, 1])] [] = true := by native_decide
theorem stepB_ok : passing.tripOk goingHints (some (0xB15A, [Shrink.box 0xB15A 0xF7 (hurtC [0] ++ homeC)])) none stillB (cuts2 [(.must, stepJ, stillB)]) [Shrink.box 0xB0E9 0xF7 (hurtC [0] ++ homeC)] [] = true := by native_decide
theorem sizeB_ok : passing.tripOk goingHints (some (0xB15A, [Shrink.box 0xB15A 0xF7 (hurtC [1] ++ homeC)])) none stillB (cuts2 [(.must, sizeJ, stillB)]) [Shrink.box 0xB0E9 0xF7 (hurtC [1] ++ groundC ++ homeC)] [] = true := by
  native_decide

theorem still_in {i : UInt16} (h : i ∈ still) : i ∈ stillB.held := List.mem_append_left _ h
theorem block_in {i : UInt16} (h : i ∈ blocks) : i ∈ stillB.held := List.mem_append_right _ h
theorem block_facts : ∀ i ∈ blocks, i < 0x800 ∧ inRanges moveRanges i = false ∧ i ≠ 0x747 ∧ i ≠ 0x09 := by
  have : (blocks.all fun i => decide (i < 0x800) && !inRanges moveRanges i && i != 0x747 && i != 0x09) = true := by native_decide
  intro i hi
  simpa [and_assoc] using List.all_eq_true.1 this i hi

/-! ## Up to his routine -/

theorem front_map {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ Idle.early :: shrinkC [0, 1], d.2.mem (c.p.ram d.1) = true) :
    Thru passing.spec [] c fun c' => passing.Ran Paused c.p.ram c' ∨
      Shrink.Mid 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Front c.p.ram c'.p.ram ∧ ∀ a ∈ blocks, c'.p.ram a = c.p.ram a := by
  refine (passing.start startB_ok h hf h2 mem).bind fun c1 R => ?_
  have f1 : passing.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) passing_limits (Area.routine passing_loader) _ _ _ _ gateB_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l' e' box same t =>
    obtain rfl := Option.some.inj e'
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ i ∈ idleB.held, c2.p.ram i = c.p.ram i := fun i hi => (t.2.1 i hi).trans (R.same i (List.mem_append_right _ hi))
    have s2 : ∀ i ∈ saved, c2.p.ram i = c.p.ram i := fun i hi => (same i hi).trans (R.same i (List.mem_append_left _ hi))
    have f3 : passing.Fit (gateBox (Idle.early :: shrinkC [0, 1])) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (List.mem_append_left _ ((by decide : ∀ d ∈ Idle.early :: shrinkC [0, 1], d.1 ∈ idleM.held) d hd))]; exact hst d hd
    refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) frontBs _ _ _ _ frontB_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m' e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · exact .inl ⟨a, b, m', e, fun i hi => (s i hi).trans (s2 i hi), fun i hi => ((h1.trans t).1 i (List.mem_append_left _ hi)).trans (w2 i (List.mem_append_left _ hi))⟩
      · cases t.1
    | fit l' e' box s t =>
      obtain rfl := Option.some.inj e'
      obtain ⟨b, hb, f'⟩ := box
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
      have d : Tocked p q := d
      have st : ∀ i ∈ idleB.held, p i = c.p.ram i := fun i hi => ((h1.trans h3).1 i hi).trans (w2 i hi)
      have k7 := st 0x747 (List.mem_append_left _ (by decide))
      have fr : Front c.p.ram q := ⟨fun i hi n7 n9 => (d.2.2.2 i n7 n9).trans (st i (List.mem_append_left _ ((by decide : ∀ i ∈ still, i ∈ idleM.held) i hi))), k7 ▸ d.1, k7 ▸ d.2.1,
        st 0x09 (List.mem_append_left _ (by decide)) ▸ d.2.2.1⟩
      refine .inr ⟨.of_fit (by decide) f', fun i hi => (s i hi).trans (s2 i hi), fr.of fun i hi => t.2.1 i (still_in hi), fun i hi => ?_⟩
      obtain ⟨_, _, n7, n9⟩ := block_facts i hi
      exact ((t.2.1 i (block_in hi)).trans (d.2.2.2 i n7 n9)).trans (st i (List.mem_append_right _ hi))

/-! ## His routine -/

theorem runs_map {c : Plan.Core} (h : Shrink.Mid 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) c) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (fl : Falls c.p.ram) :
    Thru passing.spec [] c fun c' => Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ (c'.p.ram 0x1D = 0 ∨ c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      (∀ i ∈ blocks, c'.p.ram i = c.p.ram i) ∧ ∃ p d, (∀ i ∈ still, p i = c.p.ram i) ∧ Runs p d ∧ ∀ i ∈ still, c'.p.ram i = d i := by
  have k : ∀ d ∈ hurtC [0, 1] ++ homeC, d.2.mem (c.p.ram d.1) = true := fun d hd => h.cells d (List.mem_append_left _ hd)
  have wide {u : UInt8} (hu : u = 0 ∨ u = 1) {c' : Plan.Core} (m : Shrink.Mid 0xB15A 0xF7 (hurtC [u] ++ homeC) c') : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c' := m.with fun d hd => by
    have k : ∀ d ∈ hurtC [u] ++ homeC, d.2.mem (c'.p.ram d.1) = true := fun d hd => m.cells d (List.mem_append_left _ hd)
    simp only [hurtC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact k _ (by simp [hurtC])
    · exact k _ (by simp [hurtC])
    · have e : c'.p.ram 0x70B = u := by simpa [VS.mem] using k (0x70B, .set [u]) (by simp [hurtC])
      rcases hu with rfl | rfl <;> simp [VS.mem, e]
    · exact k _ (by simp [homeC])
    · exact k _ (by simp [homeC])
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using k (0x0E, .set [0xA]) (by simp [hurtC])
  rcases hB with z | z
  · have h' : Shrink.Mid 0xB0E9 0xF7 (hurtC [0] ++ homeC) c := h.with fun d hd => by
      simp only [hurtC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact k _ (by simp [hurtC])
      · exact k _ (by simp [hurtC])
      · simp [VS.mem, z]
      · exact k _ (by simp [homeC])
      · exact k _ (by simp [homeC])
    refine (leg (m := stillB) (js := [(.must, stepJ, stillB)]) stepB_ok (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ?_
    obtain ⟨p, s, k1, st, t⟩ := Trip.must t
    have st : Stepped p s := st
    have pe : ∀ i ∈ still, p i = c.p.ram i := fun i hi => k1.1 i (still_in hi)
    have fp : Falls p := fl.congr fun i hi => pe i (by revert i; decide)
    have te : ∀ i ∈ still, c'.p.ram i = s i := fun i hi => t.2.1 i (still_in hi)
    refine ⟨wide (.inl rfl) a, b, ?_, fun i hi => ?_, p, s, pe, .inl ⟨(pe 0x70B (by decide)).trans z, st⟩, te⟩
    · have ag := st.agree ⟨fp.state, Fall.walks st.dry fp ((pe 0x70B (by decide)).trans z)⟩
      rw [te 0x1D (by decide), ag 0x1D (by decide), moveRam_eq]
      exact (move_falls' st.dry fp (by rw [pe 0x0E (by decide), eA]; decide)).state
    · obtain ⟨lt, mv, _⟩ := block_facts i hi
      exact ((t.2.1 i (block_in hi)).trans (st.same i lt mv)).trans (k1.1 i (block_in hi))
  · have h' : Shrink.Mid 0xB0E9 0xF7 (hurtC [1] ++ groundC ++ homeC) c := h.with fun d hd => by
      simp only [hurtC, groundC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact k _ (by simp [hurtC])
      · exact k _ (by simp [hurtC])
      · simp [VS.mem, z]
      · simpa [VS.mem] using fl.state
      · exact k _ (by simp [homeC])
      · exact k _ (by simp [homeC])
    refine (leg (m := stillB) (js := [(.must, sizeJ, stillB)]) sizeB_ok (by decide) (by decide) (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) h').mono fun c' ⟨a, b, t⟩ => ?_
    obtain ⟨p, s, k1, st, t⟩ := Trip.must t
    have st : Sizing p s := st
    have pe : ∀ i ∈ still, p i = c.p.ram i := fun i hi => k1.1 i (still_in hi)
    have ps : p 0x1D = 0 ∨ p 0x1D = 1 ∨ p 0x1D = 2 := by rw [pe 0x1D (by decide)]; exact fl.state
    have te : ∀ i ∈ still, c'.p.ram i = s i := fun i hi => t.2.1 i (still_in hi)
    refine ⟨wide (.inr rfl) a, b, ?_, fun i hi => ?_, p, s, pe, .inr st, te⟩
    · rw [te 0x1D (by decide), st.agree ps 0x1D (by decide)]
      exact size_state st.dry ps
    · obtain ⟨lt, mv, _⟩ := block_facts i hi
      exact ((t.2.1 i (block_in hi)).trans (st.same i lt mv)).trans (k1.1 i (block_in hi))

/-! ## One piece with several ends, and nothing followed but `m` -/

/-- **One piece** from box to one of several boxes, without cuts. -/
theorem piece_of {hints : String} {pc pc' : UInt16} {s s' : UInt8} {l : Cells} {ls : List Cells} {m : Follow}
    (ok : passing.tripOk hints (some (pc', ls.map (Shrink.box pc' s'))) none m [] [Shrink.box pc s l] [] = true) (hp : ls.all plainly = true) {c : Plan.Core} (h : Shrink.Mid pc s l c) :
    Thru passing.spec [] c fun c' => (∃ l' ∈ ls, Shrink.Mid pc' s' l' c') ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ m.Still c.p.ram c'.p.ram := by
  refine (Thru.drop (Area.trip (js := []) passing_limits (Area.routine passing_loader) _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) h.fit trivial)).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain ⟨l', hl, rfl⟩ := List.mem_map.1 hy
    exact ⟨⟨l', hl, .of_fit (List.all_eq_true.1 hp l' hl) f⟩, same, t.2⟩

/-! ## From the collision to the end -/

/-- What is known behind the collision holds at the end of the frame: his height, `$1D`, `$9F`, `$433`, his place and the rest of `lowC` stay, if he is hurt still. -/
def Reads (P : Ram → Ram → Prop) (s r' : Ram) : Prop := r' 0x0E = 0xA → ∃ x, P s x ∧ x 0x0E = 0xA ∧ ∀ i ∈ ([0xCE, 0x9F, 0x433, 0x1D, 0x6D, 0x86] : List UInt16), r' i = x i

/-- **The collision and the rest of the frame, with what the tiles say.** `run`: what is known behind the collision. -/
theorem tiled {P : Ram → Ram → Prop} {c : Plan.Core} (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c)
    (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true)
    (run : Thru passing.spec [] c fun d => Shrink.Mid 0xB15D 0xF7 (doneC [0, 1]) d ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ (∀ a ∈ ([0x746, 0x7F8] : List UInt16), d.p.ram a = c.p.ram a) ∧ P c.p.ram d.p.ram) :
    Thru passing.spec [] c (passing.Ran (fun s r' => Left s r' ∧ Reads P s r') c.p.ram) := by
  have two : Thru passing.spec [] c (passing.Ran (Reads P) c.p.ram) := by
    refine run.bind fun c1 ⟨m1, s1, o, p⟩ => ?_
    have k : ∀ d ∈ doneC [0, 1], d.2.mem (c1.p.ram d.1) = true := fun d hd => m1.cells d (List.mem_append_left _ hd)
    refine (leg (m := feetM) (js := deepJs) deep_ok (by decide) (by decide) (fun j hj r => by
      simp only [deepJs, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) m1).bind fun c2 ⟨m2, s2, t2⟩ => ?_
    have low := low_read t2
    have rng := within_iff.1 (mem_bytes.1 (k (0x747, bytes (within 0xC9 0xEF)) (by simp [Shrink.doneC])))
    have eE : c1.p.ram 0x0E ∈ ([3, 4, 0xA] : List UInt8) := by simpa [VS.mem] using k (0x0E, .set [3, 4, 0xA]) (by simp [Shrink.doneC])
    have eB : c1.p.ram 0x70B = 0 ∨ c1.p.ram 0x70B = 1 := by simpa [VS.mem] using k (0x70B, .set [0, 1]) (by simp [Shrink.doneC])
    have g (i : UInt16) (hi : i ∈ lowC) := low.same i hi
    have sl : Sleeps c2.p.ram := by
      refine ⟨?_, by rw [g 0x70B (by decide)]; exact eB, ?_, ?_, by rw [g 0x746 (by decide), o 0x746 (by simp)]; exact h0, by rw [g 0x7F8 (by decide), o 0x7F8 (by simp)]; exact h1⟩
      · rcases low.task with e | ⟨e, _⟩
        · rw [e]; exact (by decide : ∀ v ∈ ([3, 4, 0xA] : List UInt8), v ∈ ([3, 4, 6, 9, 0xA, 0xC] : List UInt8)) _ eE
        · rw [e]; decide
      · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans (by decide) rng.1)
      · rw [g 0x747 (by decide)]; exact UInt8.le_iff_toNat_le.2 (Nat.le_trans rng.2 (by decide))
    refine (Shrink.ends m2 sl).mono fun c3 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), fun e => ⟨_, p, ?_, fun i hi =>
      (R.rel.same i (by revert i; decide)).trans (g i (by revert i; decide))⟩⟩
    rcases R.rel.task with t | ⟨_, t⟩
    · rcases low.task with u | ⟨u, _⟩
      · rw [← u, ← t]; exact e
      · rw [t, u] at e; exact absurd e (by decide)
    · rw [t] at e; exact absurd e (by decide)
  exact (Thru.both_ends (behind_shove h st h0 h1) two (fun _ R => R.here.pc) fun _ R => R.here.pc).mono fun d ⟨R, S⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel, S.rel⟩

#print axioms front_map
#print axioms runs_map
#print axioms tiled
end Mapped
end Play
end Smb.Level

import Smb.Level.Surface.CastlePoleFrame

/-!
# The first frame of a low grab on the pole's right side

A low grab leaves him at `$CE` = `$A2` or more, beside the block below the pole; the next frame puts him on it, at `$A0`. `grips` has the heights `$A1` to `$A4` on the left side
only. Here they are on the right side (`$86` = `$67`). `settle r` is `r` with `$CE` = `$A0`: there he is at the last of `grips`, and the frame from `r` is one from `settle r`
(`right_frame`). The cut is `holdCut`, so the checks of the frame's halves are those of `pole_frame`.

`$A5` and more are not in the table: his feet are then too deep in the block to be put on it.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

variable {r e : Ram}

def lowHeights : List UInt8 := [0xA0, 0xA1, 0xA2, 0xA3, 0xA4]
def rightCases : List (Cells × Cells) := screens.flatMap fun sc => sizes.flatMap fun z => lowHeights.map fun y => hangCase sc z (0x67, 2, y)
theorem right_table : last.casesOk holdHints 0xB0E9 0xB15D 0xF5 hangRanges rightCases = true := by native_decide

def settle (r : Ram) : Ram := fun i => if i = 0xCE then 0xA0 else r i
theorem settle_other {i : UInt16} (h : i ≠ 0xCE) : settle r i = r i := ite_eq_right h
theorem settle_same : settle r 0xCE = 0xA0 := ite_eq_left rfl

/-- He holds the pole from the right, with his feet at the block or a few pixels into its row. -/
structure RightGrip (r : Ram) : Prop where
  grip : Grip (settle r)
  place : r 0x86 = 0x67
  height : r 0xCE ∈ lowHeights
  wait : r 0x789 ≠ 0

theorem screens_height : (screens.all fun sc => (sc ++ poleMap).all fun d => d.1 != 0xCE) = true := by native_decide

theorem pole_height : ∀ d ∈ poleMap, d.1 ≠ 0xCE := by native_decide

theorem RightGrip.cells (g : RightGrip r) : ∃ sc ∈ screens, ∃ z ∈ sizes, ∀ d ∈ gripCells sc z 0x67 2 [r 0xCE], d.2.mem (r d.1) = true := by
  obtain ⟨_, sc, hs, z, hz, p, hp, k⟩ := g.grip
  have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z p.1 p.2.1 [p.2.2]) : settle r a = v := by simpa [VS.mem] using k _ h
  have ep : p = lastGrab := last_grab p hp (by exact (one (a := 0x86) (by simp [gripCells])).symm.trans ((settle_other (by decide)).trans g.place))
    (by rw [show p.2.2 = 0xA0 from (one (a := 0xCE) (by simp [gripCells])).symm.trans settle_same]; decide)
  subst ep
  have k' : ∀ d ∈ gripCells sc z 0x67 2 [0xA0], d.1 ≠ 0xCE → d.2.mem (r d.1) = true := fun d hd n => by rw [← settle_other (r := r) n]; exact k d hd
  have far : ∀ d ∈ sc ++ poleMap, d.1 ≠ 0xCE := fun d hd => by simpa using List.all_eq_true.1 (List.all_eq_true.1 screens_height sc hs) d hd
  refine ⟨sc, hs, z, hz, fun d hd => ?_⟩
  unfold gripCells at hd
  rw [List.append_assoc] at hd
  rcases List.mem_append.1 hd with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact one_mem rfl
      | exact k' _ (by simp [gripCells]) (by dsimp only; decide)
  · exact k' d (by unfold gripCells; rw [List.append_assoc]; exact List.mem_append_right _ h) (far d h)

section
attribute [local irreducible] last hangCase nextCase holdHints poleMap screens overCases grips sizes

def rightJoint : Joint last where
  cut := holdCut
  eff r r' := DropStep (settle r) r' ∧ r' 0x86 = 0x67
  need := RightGrip
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [holdCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : ∀ d ∈ autoCells 5 1, d.2.mem (c.p.ram d.1) = true := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    have eng : c.p.ram 0x0E = 5 := by simpa [VS.mem] using auto (0x0E, .set [5]) (by simp [autoCells])
    obtain ⟨sc, hs, z, hz, g⟩ := n.cells
    have t : c.p.ram 0x789 ≤ 0x18 := by rw [← settle_other (r := c.p.ram) (by decide)]; exact n.grip.1
    have face : c.p.ram 0x33 = 2 := by simpa [VS.mem] using g (0x33, .set [2]) (by simp [gripCells])
    have hq : hangCase sc z (0x67, 2, c.p.ram 0xCE) ∈ rightCases :=
      List.mem_flatMap.2 ⟨sc, hs, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, n.height, rfl⟩⟩⟩
    refine (Area.cases right_table hq at_ fl (hang_pre (p := (0x67, 2, c.p.ram 0xCE)) g auto t n.wait) f.mem).mono ?_
    rintro c' ⟨a, b⟩
    have a' := across_wider a fun i _ h => hang_within i h
    rw [hang_post] at b
    have s : settled (c.p.ram 0xCE) = 0xA0 := by
      have : ∀ y ∈ lowHeights, settled y = 0xA0 := by decide
      exact this _ n.height
    have b : ∀ d ∈ gripPost z 3 0x67 2 [0xA0], d.2.mem (c'.p.ram d.1) = true := by dsimp only at b; rw [s] at b; exact b
    have at' {i : UInt16} {v : UInt8} (h : (i, VS.set [v]) ∈ gripPost z 3 0x67 2 [0xA0]) : c'.p.ram i = v := by simpa [VS.mem] using b _ h
    have x67 : c'.p.ram 0x86 = 0x67 := at' (by simp [gripPost])
    have hp : lastGrab ∈ grips := by unfold grips; decide
    have out : inRanges holdRanges 0xCE = true := by decide
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a' fun d hd => ?_⟩, ⟨⟨⟨fun i hi ho => ?_, z, hz, lastGrab, hp, ⟨?_, ?_, settle_same⟩, .inl ⟨?_, ?_, ?_⟩⟩, fun _ h => ?_⟩, x67⟩,
      fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    · have eng' : c'.p.ram 0x0E = 5 := (a.same 0x0E (by decide) (by decide)).trans eng
      simp only [holdNew, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact one_mem eng'
      · dsimp only; rw [at' (i := 0x1D) (v := 3) (by simp [gripPost])]; decide
      · exact one_mem (at' (by simp [gripPost]))
      · dsimp only; rw [at' (i := 0xCE) (v := 0xA0) (by simp [gripPost])]; decide
      · exact one_mem (at' (by simp [gripPost]))
    · rw [settle_other (by rintro rfl; rw [out] at ho; cases ho)]; exact a'.same i hi ho
    · rw [settle_other (by decide)]; exact n.place
    · rw [settle_other (by decide)]; exact face
    · rw [settle_other (by decide)]; exact n.wait
    · rw [settle_other (by decide)]; exact a.same 0x789 (by decide) (by decide)
    · exact b
    · rw [x67] at h; exact absurd h (by decide)
end

section
attribute [local irreducible] last poleMap way loaderCells walkList startList falls beside

theorem right_kinds : last.Kinds dropWatch stWay (0xAEF6, lastWay) dropHead (threeOf dropHead rightJoint) strideTail strideEnd where
  start := last_dropStart
  gate := ⟨_, last_dropGate⟩
  head := ⟨_, last_dropHead⟩
  tail := ⟨_, last_strideTail⟩
  within := drop_within
  ext := Area.routine last_loader
  low := last_low

theorem RightGrip.down {x : Ram} (g : RightGrip r) (w : World x) (fresh : r 0x789 = 0x18) (d : Down dropHead r x) : RightGrip x := by
  have k (i : UInt16) (hi : i ∈ gripCellsAt) (n1 : i ≠ 0x783) (n2 : i ≠ 0x789) : x i = r i := d.same i (drop_grip hi) (grip_clocks i hi n1 n2).1 (grip_clocks i hi n1 n2).2
  have t : x 0x789 = 0x17 := by rw [d.t789 (drop_grip (by decide)), fresh]; decide
  refine ⟨g.grip.move (fun i hi n1 n2 => ?_) (by rw [settle_other (by decide), t]; decide) (fun d hd => ?_), (k _ (by decide) (by decide) (by decide)).trans g.place,
    by rw [k _ (by decide) (by decide) (by decide)]; exact g.height, by rw [t]; decide⟩
  · by_cases c : i = 0xCE
    · subst c; rw [settle_same, settle_same]
    · rw [settle_other c, settle_other c]; exact k i hi n1 n2
  · rw [settle_other (pole_height d hd)]; exact w.map d hd

/-- **The first frame of a low grab on the right side**: a pause, or a frame from `settle r`. -/
theorem right_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : Known autos c.p.ram)
    (wd : World c.p.ram) (g : RightGrip c.p.ram) (fresh : c.p.ram 0x789 = 0x18) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ World r ∧ Known autos r ∧ r 0x759 = c.p.ram 0x759 ∧
      ((r 0x77F = c.p.ram 0x77F ∧ ∀ a ∈ gripCellsAt, r a = c.p.ram a) ∨
        (r 0x77F = phaseTick (c.p.ram 0x77F) ∧ Gripped (settle c.p.ram) r ∧ r 0x86 = 0x67))) c' := by
  have start : ∀ d ∈ stWay, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [stWay, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ((hd | hd) | hd) | hd
    · exact auto _ (by simp)
    · exact coins d hd
    · exact auto d (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact .inr hd)
    · exact wd.idle d hd
    · exact wd.way d hd
  have near : c.p.ram 0x86 ≤ 0x6B := by rw [g.place]; decide
  have first {x : Ram} (d : Down dropHead c.p.ram x) : World x :=
    wd.near (fun a ha => d.same a (drop_scene ha) (scene_keep ha).1 (scene_keep ha).2.1) near (by rw [d.same _ (drop_grip (by decide)) (by decide) (by decide)]; exact near)
  have scene_ce : ∀ a ∈ sceneCells, a ≠ 0xCE := fun a ha n => by
    have h := (scene_keep ha).2.2
    subst n; revert h; decide
  have went {e : Ram} (t : Trip false true dropHead (effs2 (threeOf dropHead rightJoint)) c.p.ram e) :
      World e ∧ e 0x77F = phaseTick (c.p.ram 0x77F) ∧ Gripped (settle c.p.ram) e ∧ e 0x759 = c.p.ram 0x759 ∧ e 0x86 = 0x67 := by
    obtain ⟨x, y, d, eff, st⟩ := three_through t
    obtain ⟨⟨w, _⟩, x67⟩ : DropStep (settle x) y ∧ y 0x86 = 0x67 := eff
    have wx := first d
    have k : ∀ a ∈ gripCellsAt, e a = y a := fun a ha => st.1 a (drop_grip ha)
    have p67 : e 0x86 = 0x67 := (k _ (by decide)).trans x67
    have down (i : UInt16) (hi : i ∈ gripCellsAt) (n1 : i ≠ 0x783) (n2 : i ≠ 0x789) : x i = c.p.ram i :=
      d.same i (drop_grip hi) (grip_clocks i hi n1 n2).1 (grip_clocks i hi n1 n2).2
    refine ⟨wx.near (fun a ha => (st.1 a (drop_scene ha)).trans ((w.same a (scene_keep ha).1 (scene_keep ha).2.2).trans (settle_other (scene_ce a ha))))
      (by rw [down _ (by decide) (by decide) (by decide)]; exact near) (by rw [p67]; decide), ?_, ?_, ?_, p67⟩
    · rw [st.1 _ drop_phase, w.same _ (by decide) (by decide), settle_other (by decide)]; exact d.phase drop_phase
    · refine .inr ⟨settle x, y, fun i hi n1 n2 => ?_, ?_, ?_, w, k⟩
      · by_cases c : i = 0xCE
        · subst c; rw [settle_same, settle_same]
        · rw [settle_other c, settle_other c]; exact down i hi n1 n2
      · rw [settle_other (by decide), settle_other (by decide)]; exact d.t783 (drop_grip (by decide))
      · rw [settle_other (by decide), settle_other (by decide)]; exact d.t789 (drop_grip (by decide))
    · rw [k _ (by decide), w.same _ (by decide) (by decide), settle_other (by decide)]; exact down _ (by decide) (by decide) (by decide)
  have x := right_kinds.route he start (three_needs fun x d => g.down (first d) fresh d) fun _ _ _ t => tail_needs (went t).1
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have five : ∀ d ∈ autos, d.1 ∈ gripCellsAt ∧ d.1 ≠ 0xCE := by decide
  rcases e.ram.2 with t | ⟨s1, _, t, t'⟩
  · have st := three_halt t
    have k : ∀ a ∈ gripCellsAt, c'.p.ram a = c.p.ram a := fun a ha => st.1 a (drop_grip ha)
    exact ⟨n1, { e with ram := ⟨e.ram.1, wd.same (fun a ha => st.1 a (drop_scene ha)) (k _ (by decide)), fun d hd => by rw [k _ (five d hd).1]; exact auto d hd,
      k _ (by decide), .inl ⟨st.1 _ drop_phase, k⟩⟩ }⟩
  · obtain ⟨w1, p1, g1, u1, x1⟩ := went t
    obtain ⟨k, w2⟩ := tail_keeps w1 t'
    have k' : ∀ a ∈ gripCellsAt, c'.p.ram a = s1 a := fun a ha => k a (grip_tail a ha)
    have g2 : Gripped (settle c.p.ram) c'.p.ram := by
      rcases g1 with q | ⟨a, b, q1, q2, q3, q4, q5⟩
      · exact .inl fun i hi => (k' i hi).trans (q i hi)
      · exact .inr ⟨a, b, q1, q2, q3, q4, fun i hi => (k' i hi).trans (q5 i hi)⟩
    exact ⟨n1, { e with ram := ⟨e.ram.1, w2, auto_keep (fun d hd => by rw [settle_other (five d hd).2]; exact auto d hd) g2, (k' _ (by decide)).trans u1,
      .inr ⟨(k _ (by decide)).trans p1, g2, (k' _ (by decide)).trans x1⟩⟩ }⟩
end

#print axioms right_frame
end Smb.Level.Surface.Home

import Smb.Level.Surface.CastleHoldA
import Smb.Level.Surface.CastleHoldB
import Smb.Level.Surface.CastleHoldC
import Smb.Level.Surface.CastlePoleB
import Smb.Level.Surface.CastleGripCells

/-!
# On the pole with `$0E = 5`: his routine as a joint

`holdJoint`: the cut `$B0E9` to `$B15D`, with what the tables of `CastleHoldA`-`CastleHoldC` say of it. It needs the pole's columns of the block buffer as they
are in the level (`Grip`). `poleDown`: the timers' loop, with `$783` and `$789`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

theorem hang_table {sc : Cells} (h : sc ∈ screens) : hangOk sc = true := by
  simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact hang_table0
  · exact hang_table1
  · exact hang_table2
theorem next_table {sc : Cells} (h : sc ∈ screens) : nextOk sc = true := by
  simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact next_table0
  · exact next_table1
  · exact next_table2

/-- He holds the pole with `$0E = 5`: his cells, the screen and the pole in the block buffer. -/
def Grip (r : Ram) : Prop := r 0x789 ≤ 0x18 ∧
  ∃ sc ∈ screens, ∃ z ∈ sizes, ∃ p ∈ grips, ∀ d ∈ gripCells sc z p.1 p.2.1 [p.2.2], d.2.mem (r d.1) = true

/-- What his routine does on the pole. -/
structure HoldStep (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges holdRanges a = false → r' a = r a
  move : ∃ z ∈ sizes, ∃ p ∈ grips, (r 0x86 = p.1 ∧ r 0x33 = p.2.1 ∧ r 0xCE = p.2.2) ∧
    ((r 0x789 ≠ 0 ∧ r' 0x789 = r 0x789 ∧ ∀ d ∈ gripPost z 3 p.1 p.2.1 [settled p.2.2], d.2.mem (r' d.1) = true) ∨
      (r 0x789 = 0 ∧ ∀ d ∈ nextPost z p, d.2.mem (r' d.1) = true))

/-- What the box behind it says. -/
def holdNew : Cells := [(0x0E, .set [5]), (0x1D, .set [0, 2, 3]), (0xB5, .set [1]), (0xCE, .set [0x9E, 0x9F, 0xA0]), (0x490, .set [0xFF])]

def holdCut : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (autoCells 5 1).all fun d => (known last.G b d.1).sub d.2
  after b := [pastBox b 0xB15D holdRanges holdNew]

theorem waits_mem {t : UInt8} (h : t ≤ 0x18) (n : t ≠ 0) : t ∈ waits24 := by
  have h := UInt8.le_iff_toNat_le.1 h
  have n : t.toNat ≠ 0 := fun e => n (UInt8.toNat_inj.1 e)
  rw [show (0x18 : UInt8).toNat = 24 from rfl] at h
  refine List.mem_map.2 ⟨t.toNat - 1, List.mem_range.2 (by omega), ?_⟩
  rw [show t.toNat - 1 + 1 = t.toNat by omega]; exact UInt8.ofNat_toNat

theorem across_wider {end_ : UInt16} {s : UInt8} {w w' : List (UInt16 × UInt16)} {r : Ram} {c : Plan.Core} (q : last.Across end_ s w r c)
    (h : ∀ a, a < 0x800 → inRanges w' a = false → inRanges w a = false) : last.Across end_ s w' r c :=
  ⟨q.here, q.flags, q.mem, fun a la ha => q.same a la (h a la ha)⟩

theorem hang_within (a : UInt16) (h : inRanges holdRanges a = false) : inRanges hangRanges a = false := by
  have h : ∀ d ∈ holdRanges, (d.1 ≤ a && a ≤ d.2) = false := by simpa [inRanges] using h
  have : ∀ d ∈ hangRanges, (d.1 ≤ a && a ≤ d.2) = false := fun d hd => h d (List.mem_filter.1 hd).1
  simpa [inRanges] using this

section
attribute [local irreducible] gripCells setAll
theorem hang_pre {sc : Cells} {z : UInt8 × UInt8} {p : UInt8 × UInt8 × UInt8} {r : Ram} (g : ∀ d ∈ gripCells sc z p.1 p.2.1 [p.2.2], d.2.mem (r d.1) = true)
    (auto : ∀ d ∈ autoCells 5 1, d.2.mem (r d.1) = true) (h : r 0x789 ≤ 0x18) (n : r 0x789 ≠ 0) : ∀ d ∈ (hangCase sc z p).1, d.2.mem (r d.1) = true := by
  unfold hangCase
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · exact (List.mem_append.1 hd).elim (g d) (auto d)
  · rw [List.mem_singleton.1 hd]; simpa [VS.mem] using waits_mem h n
theorem next_pre {sc : Cells} {z : UInt8 × UInt8} {p : UInt8 × UInt8 × UInt8} {r : Ram} (g : ∀ d ∈ gripCells sc z p.1 p.2.1 [p.2.2], d.2.mem (r d.1) = true)
    (auto : ∀ d ∈ autoCells 5 1, d.2.mem (r d.1) = true) (h : r 0x789 = 0) : ∀ d ∈ (nextCase sc z p).1, d.2.mem (r d.1) = true := by
  unfold nextCase
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · exact (List.mem_append.1 hd).elim (g d) (auto d)
  · rw [List.mem_singleton.1 hd]; simp [VS.mem, h]
end

section
attribute [local irreducible] last hangCase nextCase holdHints poleMap screens overCases grips sizes

theorem hang_run {sc : Cells} (hs : sc ∈ screens) {q : Cells × Cells} (hq : q ∈ overCases hangCase sc) {c : Plan.Core} (h : At 0xB0E9 0xF5 c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (pre : ∀ d ∈ q.1, d.2.mem (c.p.ram d.1) = true) (m : last.Mem c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 hangRanges c.p.ram c' ∧ ∀ d ∈ q.2, d.2.mem (c'.p.ram d.1) = true :=
  Area.cases (hang_table hs) hq h hf pre m
theorem next_run {sc : Cells} (hs : sc ∈ screens) {q : Cells × Cells} (hq : q ∈ overCases nextCase sc) {c : Plan.Core} (h : At 0xB0E9 0xF5 c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (pre : ∀ d ∈ q.1, d.2.mem (c.p.ram d.1) = true) (m : last.Mem c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 holdRanges c.p.ram c' ∧ ∀ d ∈ q.2, d.2.mem (c'.p.ram d.1) = true :=
  Area.cases (next_table hs) hq h hf pre m

theorem over_mem {f : Cells → UInt8 × UInt8 → UInt8 × UInt8 × UInt8 → Cells × Cells} {sc : Cells} {z : UInt8 × UInt8} (hz : z ∈ sizes)
    {p : UInt8 × UInt8 × UInt8} (hp : p ∈ grips) : f sc z p ∈ overCases f sc := by
  unfold overCases; exact List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨p, hp, rfl⟩⟩
theorem hang_post (sc : Cells) (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : (hangCase sc z p).2 = gripPost z 3 p.1 p.2.1 [settled p.2.2] := by unfold hangCase; rfl
theorem next_post (sc : Cells) (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : (nextCase sc z p).2 = nextPost z p := by unfold nextCase; rfl
theorem settled_mem {p : UInt8 × UInt8 × UInt8} (hp : p ∈ grips) : settled p.2.2 ∈ [0x9E, 0x9F, 0xA0] := by
  have : ∀ p ∈ grips, settled p.2.2 ∈ ([0x9E, 0x9F, 0xA0] : List UInt8) := by native_decide
  exact this p hp

def holdJoint : Joint last where
  cut := holdCut
  eff := HoldStep
  need := Grip
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [holdCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : ∀ d ∈ autoCells 5 1, d.2.mem (c.p.ram d.1) = true := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    obtain ⟨t, sc, hs, z, hz, p, hp, g⟩ := n
    have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z p.1 p.2.1 [p.2.2]) : c.p.ram a = v := by simpa [VS.mem] using g _ h
    have here : c.p.ram 0x86 = p.1 ∧ c.p.ram 0x33 = p.2.1 ∧ c.p.ram 0xCE = p.2.2 := ⟨one (by simp [gripCells]), one (by simp [gripCells]), one (by simp [gripCells])⟩
    have eng : c.p.ram 0x0E = 5 := by simpa [VS.mem] using auto (0x0E, .set [5]) (by simp [autoCells])
    have key : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 holdRanges c.p.ram c' ∧ HoldStep c.p.ram c'.p.ram := by
      by_cases t0 : c.p.ram 0x789 = 0
      · refine (next_run hs (over_mem hz hp) at_ fl (next_pre g auto t0) f.mem).mono fun c' ⟨a, b⟩ => ⟨a, a.same, z, hz, p, hp, here, .inr ⟨t0, ?_⟩⟩
        rw [next_post] at b; exact b
      · refine (hang_run hs (over_mem hz hp) at_ fl (hang_pre g auto t t0) f.mem).mono fun c' ⟨a, b⟩ => ?_
        have a' := across_wider a fun i _ h => hang_within i h
        rw [hang_post] at b
        exact ⟨a', a'.same, z, hz, p, hp, here, .inl ⟨t0, a.same 0x789 (by decide) (by decide), b⟩⟩
    refine key.mono ?_
    rintro c' ⟨a, e⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a ?_⟩, e, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    obtain ⟨z, hz, p, hp, _, e'⟩ := e.move
    have eng' : c'.p.ram 0x0E = 5 := (a.same 0x0E (by decide) (by decide)).trans eng
    have ok (st x f' : UInt8) (hst : st ∈ [0, 2, 3]) (g' : ∀ d ∈ gripPost z st x f' [settled p.2.2], d.2.mem (c'.p.ram d.1) = true) :
        ∀ d ∈ holdNew, d.2.mem (c'.p.ram d.1) = true := by
      have y := settled_mem hp
      have e1 : c'.p.ram 0x1D = st := by simpa [VS.mem] using g' (0x1D, .set [st]) (by simp [gripPost])
      have e2 : c'.p.ram 0xCE = settled p.2.2 := by simpa [VS.mem] using g' (0xCE, .set [settled p.2.2]) (by simp [gripPost])
      have e4 : c'.p.ram 0xB5 = 1 := by simpa [VS.mem] using g' (0xB5, .set [1]) (by simp [gripPost])
      have e3 : c'.p.ram 0x490 = 0xFF := by simpa [VS.mem] using g' (0x490, .set [0xFF]) (by simp [gripPost])
      intro d hd
      simp only [holdNew, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · simp [VS.mem, eng']
      · simpa [VS.mem, e1] using hst
      · simp [VS.mem, e4]
      · simpa [VS.mem, e2] using y
      · simp [VS.mem, e3]
    rcases e' with ⟨_, _, g'⟩ | ⟨_, g'⟩
    · exact ok 3 _ _ (by decide) g'
    · have g' := fun d hd => g' d (List.mem_cons_of_mem _ hd)
      unfold nextPostTail at g'
      split at g'
      · exact ok 3 _ _ (by decide) g'
      · refine ok _ _ _ ?_ g'
        unfold released; split <;> decide

/-- What the timers' loop does. -/
structure PoleDown (r r' : Ram) : Prop where
  t783 : r' 0x783 = lower (r 0x783)
  t789 : r' 0x789 = lower (r 0x789)
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

def poleDown : Joint last where
  cut := timersCut
  eff := PoleDown
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have at_ : At 0x8100 0xFC c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have tb := Area.casesAt pole_783 (List.mem_map.2 ⟨c.p.ram 0x783, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have tc := Area.casesAt pole_789 (List.mem_map.2 ⟨c.p.ram 0x789, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have all := tb.both tc List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc
    refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨q, p2⟩, _, p3⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨?_, ?_, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    · simpa [VS.mem] using p2 _ (List.mem_singleton.2 rfl)
    · simpa [VS.mem] using p3 _ (List.mem_singleton.2 rfl)
end

#print axioms holdJoint
#print axioms poleDown

/-! ## A frame with it -/

def gripHead : Follow := { held := gripCellsAt ++ poleMap.map (·.1) }
def gripStations : List (Station last) :=
  [(.must, pauseJoint last last_limits, gripHead), (.gate, poleDown, gripHead), (.must, holdJoint, gripHead)]
def gripLoadJ (h : last.loadKeeps gripCellsAt = true) : Joint last :=
  loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) gripCellsAt h
def headCutsG : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, gripHead), (.gate, timersCut, gripHead), (.must, holdCut, gripHead)]
def gripHeadHints : String := frameHints ++ "track 776\nsplitcr 776 80f0 8178\ntrack e\ntrack 747\ntrack 746\ntrack 6fc\ntrack 1d\ntrack b5\ntrack ce\ntrack 490\ntrack 723\ntrack 70b\n"

end Smb.Level.Surface.Home

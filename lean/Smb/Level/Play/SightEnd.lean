import Smb.Level.Play.SightKit
import Smb.Level.Play.SeeEnd

/-!
# `$755` in a frame of normal control at any size: behind the enemies

`SeeEnd` asks for `$756` = `$79E` = 0. Here nothing is asked of his size or of an injury before: while `$79E` counts down he is drawn only when the frame counter `$09` is even, and `$755` is
taken when he is drawn. So the call that draws him is one cut (`drawJoint`, `$AF16` to `$AF19`): behind it `$755` is `$3AD`, or `$755` is as it was, `$09` is odd and `$79E` is not 0
(`Drew`). Two small tables say so: that the high half and the low half of `$3AD` get to `$755`, and that the way past writes nothing. The other cuts are those of `LockKit` and `SeeEnd`.
`Area.SightChecks` is what is run for an area.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Level.Room (lowerCases)

/-! ## The draw -/

def drawRanges : List (UInt16 × UInt16) :=
  [(0, 7), (0x1F4, 0x1F9), (0x200, 0x2FF), (0x6D5, 0x6D5), (0x70D, 0x70D), (0x711, 0x711), (0x755, 0x755), (0x781, 0x781)]
def evenTurn : List UInt8 := allBytes.filter fun v => v &&& 1 == 0
def oddTurn : List UInt8 := allBytes.filter fun v => v &&& 1 == 1
def hurting : List UInt8 := allBytes.filter fun v => v != 0
def evenCase (l : List UInt8) : Cells × Cells := ([(9, .set evenTurn), (0x3AD, .set l), (0x70B, .set [0])], [(0x755, .set l)])
def oddCase (l : List UInt8) : Cells × Cells := ([(9, .set oddTurn), (0x3AD, .set l), (0x70B, .set [0]), (0x79E, .set [0])], [(0x755, .set l)])
/-- The bytes with these bits. -/
def halfOf (m u : UInt8) : List UInt8 := allBytes.filter fun v => v &&& m == u
def pastCase : Cells × Cells := ([(9, .set oddTurn), (0x79E, .set hurting)], [])
def halves (m : UInt8) : List (List UInt8) := (allBytes.filter fun u => u &&& m == u).map (halfOf m)
def drawCases : List (Cells × Cells) := (halves 0xF0 ++ halves 0x0F).flatMap fun l => [evenCase l, oddCase l]
def drawHints : String := frameHints ++ "track 755\ntrack 3ad\ntrack 79e\ntrack 9\n"

/-- The two tables. -/
structure Area.DrawOk (A : Area) : Prop where
  drawn : A.casesOk drawHints 0xAF16 0xAF19 0xF9 drawRanges drawCases = true
  past : A.casesOk drawHints 0xAF16 0xAF19 0xF9 [(0x1F8, 0x1F9)] [pastCase] = true

def drawCut (A : Area) : Cut where
  pc := 0xAF16
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b && (known A.G b 0x70B).sub (.set [0])
  after b := [pastBox b 0xAF19 drawRanges []]

/-- He is drawn, or `$755` stays: in an odd frame, while `$79E` counts down. -/
structure Drew (r r' : Ram) : Prop where
  seen : r' 0x755 = r 0x3AD ∨ r' 0x755 = r 0x755 ∧ r 9 &&& 1 = 1 ∧ r 0x79E ≠ 0
  same : ∀ a, a < 0x800 → inRanges drawRanges a = false → r' a = r a

def drawJoint (A : Area) (T : A.DrawOk) : Joint A where
  cut := drawCut A
  eff := Drew
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [drawCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF16 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : (VS.set [0]).mem (c.p.ram 0x70B) = true := VS.sub_sound h4 (known_mem hh 0x70B)
    have me {l : List UInt8} {v : UInt8} (h : v ∈ l) : (VS.set l).mem v = true := by simpa [VS.mem] using h
    have all (v : UInt8) : v ∈ allBytes := Play.mem_allBytes v
    have fin {c' : Plan.Core} (a : A.Across 0xAF19 0xF9 drawRanges c.p.ram c') (s : c'.p.ram 0x755 = c.p.ram 0x3AD ∨ c'.p.ram 0x755 = c.p.ram 0x755 ∧ c.p.ram 9 &&& 1 = 1 ∧ c.p.ram 0x79E ≠ 0) :
        (∃ y ∈ (drawCut A).after x, A.Fit y c') ∧ Drew c.p.ram c'.p.ram ∧ ∀ i ∈ saved, c'.p.ram i = c.p.ram i :=
      ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => absurd hd List.not_mem_nil⟩, ⟨s, a.same⟩, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    have both (k : List UInt8 → Cells × Cells) (hk : ∀ l, k l ∈ [evenCase l, oddCase l]) (e : ∀ l, (k l).2 = [(0x755, .set l)])
        (pre : ∀ l, c.p.ram 0x3AD ∈ l → ∀ d ∈ (k l).1, d.2.mem (c.p.ram d.1) = true) :
        Thru A.spec V c fun c' => (∃ y ∈ (drawCut A).after x, A.Fit y c') ∧ Drew c.p.ram c'.p.ram ∧ ∀ i ∈ saved, c'.p.ram i = c.p.ram i := by
      have half (m : UInt8) (hm : m = 0xF0 ∨ m = 0x0F) : Thru A.spec (0xAF19 :: V) c fun c' => A.Across 0xAF19 0xF9 drawRanges c.p.ram c' ∧ c'.p.ram 0x755 &&& m = c.p.ram 0x3AD &&& m := by
        have hl : halfOf m (c.p.ram 0x3AD &&& m) ∈ halves 0xF0 ++ halves 0x0F := by
          have : halfOf m (c.p.ram 0x3AD &&& m) ∈ halves m := List.mem_map.2 ⟨_, List.mem_filter.2 ⟨all _, by simp only [beq_iff_eq]; bv_decide⟩, rfl⟩
          rcases hm with rfl | rfl
          · exact List.mem_append_left _ this
          · exact List.mem_append_right _ this
        refine (Area.casesAt T.drawn (List.mem_flatMap.2 ⟨_, hl, hk _⟩) at_ fl (pre _ (List.mem_filter.2 ⟨all _, by simp⟩)) f.mem).mono fun c' ⟨a, p⟩ => ⟨a, ?_⟩
        have p := p (0x755, .set (halfOf m (c.p.ram 0x3AD &&& m))) (by rw [e]; exact List.mem_cons_self)
        have p : c'.p.ram 0x755 ∈ halfOf m (c.p.ram 0x3AD &&& m) := by simpa [VS.mem] using p
        simpa using (List.mem_filter.1 p).2
      refine ((Thru.both (half 0xF0 (.inl rfl)) (half 0x0F (.inr rfl)) List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid
        fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' ⟨⟨a, p⟩, _, q⟩ => fin a (.inl ?_)
      revert p q; generalize c'.p.ram 0x755 = u; generalize c.p.ram 0x3AD = v; intro p q; bv_decide
    have two : c.p.ram 9 &&& 1 = 0 ∨ c.p.ram 9 &&& 1 = 1 := by generalize c.p.ram 9 = v; bv_decide
    rcases two with e | e
    · refine both evenCase (fun _ => by simp) (fun _ => rfl) fun l hl d hd => ?_
      simp only [evenCase, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact me (List.mem_filter.2 ⟨all _, by simpa using e⟩)
      · exact me hl
      · exact z
    · by_cases w : c.p.ram 0x79E = 0
      · refine both oddCase (fun _ => by simp) (fun _ => rfl) fun l hl d hd => ?_
        simp only [oddCase, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact me (List.mem_filter.2 ⟨all _, by simpa using e⟩)
        · exact me hl
        · exact z
        · exact me (List.mem_singleton.2 w)
      · refine (Area.cases T.past (List.mem_singleton.2 rfl) at_ fl (fun d hd => ?_) f.mem).mono fun c' ⟨a, _⟩ =>
          fin ⟨a.here, a.flags, a.mem, fun i hi hw => a.same i hi ?_⟩ (.inr ⟨a.same _ (by decide) (by decide), e, w⟩)
        · simp only [pastCase, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact me (List.mem_filter.2 ⟨all _, by simpa using e⟩)
          · exact me (List.mem_filter.2 ⟨all _, by simpa using w⟩)
        · revert hw; simp only [inRanges, drawRanges, List.any_cons, List.any_nil]; generalize i = j; bv_decide

/-! ## The second half -/

def sightEnds (ex : List UInt16) : Follow := withMore ex (lockEnds (foes [0x70B] small))
/-- Behind the draw: an injury sets `$79E` to 8. -/
def sightLast : Follow := { sightEnds [0x755] with loose := (0x79E, .set [8]) :: (sightEnds [0x755]).loose }

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (hr : A.puts relCells = true) (hd : A.DrawOk) (h : A.loadKeeps seeAll = true)
def Area.Kit.sightLoad : Joint A := loadJointIn A k.lim k.need k.fits k.loads seeAll h
def Area.Kit.sightTail : List (Station A) :=
  [(.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, sightEnds [0x755]), (.opt, hitJoint A k.lim [0xB] k.hitB, sightEnds [0x755]), (.each, drawnJoint A k.lim, sightEnds [0x755]),
    (.each, relJoint A k.lim hr, sightEnds [0x755, 0x3AD]), (.each, drawJoint A hd, sightLast),
    (.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, sightLast), (.opt, hitJoint A k.lim [0xB] k.hitB, sightLast), (.must, k.sightLoad h, sightLast)]
end

/-- What is run for an area. -/
structure Area.SightChecks {A : Area} {s0 top : Nat} (k : A.Kit s0 top) : Prop where
  cool : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true
  hole : A.puts holeCells = true
  rel : A.puts relCells = true
  draw : A.DrawOk
  keeps : A.loadKeeps seeAll = true
  start : A.startOk sightWatch = true
  gate : ∃ h, A.gateOk h sightWatch = true
  head : ∃ h, A.tripOk h (some (0xAEF6, lastBack k.downs)) none sightWait (cuts2 (k.sightHead cool hole)) [gateBox st8] [] = true
  tail : ∃ h, A.tripOk h none none (withMore [0x755] (lockEnds (foes [0x70B] []))) (cuts2 (k.sightTail rel draw keeps)) (lastBack k.downs) [] = true

#print axioms drawJoint
end Smb.Level.Play

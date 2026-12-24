import Smb.Level.Surface.LastWalk
import Smb.Level.Play.CastleStep
import Smb.Sim.RoutOneTwoJoin
import Smb.Sim.RoutOneTwoJump

/-!
# His routine during the walk to the castle, as a function

`autoJoint`: from `$B0E9` to the collision at `$B15A` with S = `$F5`, which is where `PlayerEndLevel` calls his routine. It is `moveRam`, as in normal play
(`moveJoint`), from any state: any height, any speed, any screen. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Model.Play Smb.Exec.Game

/-! ## The routine -/

/-- The return address behind `jsr $B0E9` in `PlayerEndLevel`, and the frame above it. -/
def Below (x : Ram) : Prop := x 0x1F6 = 0xCE ∧ x 0x1F7 = 0xB2 ∧ FrameOk 0xF7 x

/-- The rest of the model is not used here. -/
def plainFns : Fns0 := ⟨id, id, id, id, id, id, id, id, id, id⟩

theorem move_part {x : Ram} (w : Walks (msPreApply x)) (n : x 0x1D ≠ 3) :
    movePart plainFns.full (plainFns.full.msPre x) = stepRam (msPreApply x) := by
  have e : plainFns.full.msPre x = msPreApply x := by
    change (if x 0x1D = 3 then _ else msPreApply x) = _
    simp only [n, ite_false]
  rw [e]
  generalize msPreApply x = q at w
  have o (i : UInt16) (h : i ≠ 0x789) : Model.Play.Ram.set q 0x789 0x18 i = q i := Ram.set_ne _ _ h
  rcases w.state with s | s | s
  · simp [movePart, stepRam, w.size, s]
  · have g : plainFns.full.jumpSwim (Model.Play.Ram.set q 0x789 0x18) = jumpSwimApply (Model.Play.Ram.set q 0x789 0x18) := by
      change (if _ then jumpSwimApply _ else _) = _
      rw [ite_eq_left (by rw [o _ (by decide), o _ (by decide), o _ (by decide)]; exact ⟨w.spring, w.vertical, w.dry⟩)]
    simp [movePart, stepRam, w.size, s, g]
  · have g : plainFns.full.falling (Model.Play.Ram.set q 0x789 0x18) = fallingApply (Model.Play.Ram.set q 0x789 0x18) := by
      change (if _ then fallingApply _ else _) = _
      rw [ite_eq_left (by rw [o _ (by decide), o _ (by decide)]; exact ⟨w.spring, w.vertical⟩)]
    simp [movePart, stepRam, w.size, s, g]

theorem any_fn (f : Ram → Ram) : FnKeeps (fun _ => True) f := fun _ _ _ _ => trivial

/-- From his routine to the collision. -/
theorem auto_run {r : Ram} (w : Steady r) : ∃ W, Run (ShiftStage (fun _ => True) r 0xB0E9 0xF5 Below) W 0xB15A (ShiftStage (fun _ => True) (moveRam r) 0xB15A 0xF5 Below) := by
  have hs : Shifted.Depth 0xF5 := .inr rfl
  have st : ShiftStable 0xF5 Below := Shifted.castleCaller.stable
  have K : Shifted.GroundKeeps (fun _ => True) := ⟨any_fn _, any_fn _, any_fn _⟩
  have n : ctrlInApply r 0x1D ≠ 3 := by
    have e : ctrlInApply r 0x1D = r 0x1D := by simp (config := { decide := true }) [ctrlInApply]
    rw [e]; rcases w.state with h | h | h <;> rw [h] <;> decide
  have o (i : UInt16) (h : i ≠ 0x789) : Model.Play.Ram.set (msPreApply (ctrlInApply r)) 0x789 0x18 i = msPreApply (ctrlInApply r) i := Ram.set_ne _ _ h
  have hm : Shifted.Movement (fun _ => True) 0xF5 Below plainFns.full (ctrlInApply r) := by
    rcases w.walks.state with e | e | e
    · exact Shifted.walk hs st K plainFns _ n w.walks.size e
    · exact Shifted.jump hs st (any_fn _) (any_fn _) (any_fn _) plainFns _ n w.walks.size e
        ⟨(o _ (by decide)).trans w.walks.spring, by rw [o _ (by decide)]; exact w.walks.vertical, (o _ (by decide)).trans w.walks.dry⟩
    · exact Shifted.fall hs st (any_fn _) (any_fn _) (any_fn _) plainFns _ n w.walks.size e
        ⟨(o _ (by decide)).trans w.walks.spring, by rw [o _ (by decide)]; exact w.walks.vertical⟩
  unfold Shifted.Movement at hm
  rw [move_part w.walks n] at hm
  exact ⟨_, ((((((Shifted.ctrlIn hs st (any_fn _) r).then hm).then (Shifted.ctrl2 hs st (any_fn _) _)).then
    (Shifted.scroll hs st (any_fn _) _)).then (Shifted.offs hs st (fun _ _ _ _ _ => trivial) _)).then
    (Shifted.rel hs st (any_fn _) _)).then (Shifted.bbox hs st (fun _ _ _ _ _ => trivial) _)⟩

/-! ## The cut -/

/-- What the stretch writes: `moveRanges`, one call deeper. -/
def autoRanges : List (UInt16 × UInt16) := moveRanges.map fun r => if r.1 == 0x1EF then (0x1ED, 0x1F5) else r

def autoStack : Cells := (0x1F6, .set [0xCE]) :: (0x1F7, .set [0xB2]) :: moveStack
def autoStart : Cells := [(0x0E, .set [5]), (0x6FC, .set [1])]

def autoCut (g : Global) : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && (autoStart ++ autoStack).all (fun d => (known g b d.1).sub d.2) && low b
  after b := [{ b with pc := 0xB15A, a := .top, x := .top, y := .top, p := .set flags, cells := b.cells.filter fun c => !inRanges autoRanges c.1 }]

def Area.autoOk (A : Area) (hints : String) : Bool :=
  A.stretchOk hints 0xB0E9 0xB15A 0xF5 autoStart autoRanges && isZero (gAt A.G 0x704) && isZero (gAt A.G 0x70E)

/-- The stretch writes only its cells, and from a steady state it is the movement function. -/
structure Autoed (r r' : Ram) : Prop where
  engine : r 0x0E = 5
  right : r 0x6FC = 1
  same : ∀ a, a < 0x800 → inRanges autoRanges a = false → r' a = r a
  dry : Fall.Dry r
  agree : Steady r → AgreeM r' (moveRam r)

def autoJoint (A : Area) {hints : String} (hp : A.autoOk hints = true) : Joint A where
  cut := autoCut A.G
  eff := Autoed
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [Area.autoOk, Bool.and_eq_true] at hp
    obtain ⟨⟨hst, h704⟩, h70E⟩ := hp
    simp only [autoCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, hc⟩, hlow⟩ := hpre
    have val {a : UInt16} {u : UInt8} (h : (a, VS.set [u]) ∈ autoStart ++ autoStack) : c.p.ram a = u := by
      simpa [VS.mem] using VS.sub_sound (hc _ h) (known_mem hh a)
    have here : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
    have dry : Fall.Dry c.p.ram := ⟨zero_mem h704 (f.mem.glob _), zero_mem h70E (f.mem.glob _)⟩
    have table := Area.stretch hst here (mem_flags _ (VS.sub_sound hpf hh.p)) (fun d hd => by
      exact VS.sub_sound (hc d (List.mem_append_left _ hd)) (known_mem hh d.1)) f.mem
    have fin (c' : Plan.Core) (q : A.Across 0xB15A 0xF5 autoRanges c.p.ram c') (g : Steady c.p.ram → AgreeM c'.p.ram (moveRam c.p.ram)) :
        (∃ y ∈ (autoCut A.G).after x, A.Fit y c') ∧ Autoed c.p.ram c'.p.ram ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
      refine ⟨⟨_, List.mem_singleton.2 rfl, q.here.code, q.here.nmiOff, ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_, q.mem.glob, fun _ _ => rfl⟩, q.mem⟩,
        ⟨val (by simp [autoStart]), val (by simp [autoStart]), q.same, dry, g⟩, fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
      intro d hd
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [q.same _ (by simpa using List.all_eq_true.1 hlow d hd) (by simpa using hn)]; exact hh.cells d hd
    by_cases w : Steady c.p.ram
    · obtain ⟨W, run⟩ := auto_run w
      have frame : FrameOk 0xF7 c.p.ram := by
        intro e he
        have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [autoStart, autoStack, moveStack])
      refine ((table.segOk run ⟨here, fun _ _ => rfl, trivial, val (by simp [autoStart, autoStack]), val (by simp [autoStart, autoStack]), frame⟩ List.mem_cons_self
        fun _ q => q.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
      exact fun c' ⟨q, v⟩ => fin c' q fun _ => v.agree
    · exact (table.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' q => fin c' q fun s => absurd s w

theorem auto_ranges : ((List.range 0x800).all fun n => inRanges moveRanges n.toUInt16 || n.toUInt16 == 0x1ED || n.toUInt16 == 0x1EE || !inRanges autoRanges n.toUInt16) = true := by
  native_decide

theorem stepRam_resp : RespM stepRam := by
  intro x y h
  have e : x 0x1D = y 0x1D := h _ (by decide)
  have k := still_789.resp _ _ h
  unfold stepRam
  rw [e]
  cases y 0x1D == 0 <;> cases y 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact still_fa.resp _ _ k
  · exact still_js.resp _ _ k
  · exact still_ground.resp _ _ k
  · exact still_ground.resp _ _ k
theorem moveRam_resp {x y : Ram} (h : AgreeM x y) : AgreeM (moveRam x) (moveRam y) :=
  still_rel.resp _ _ (still_scroll.resp _ _ (still_ctrl2.resp _ _ (stepRam_resp _ _ (still_ms.resp _ _ (still_ctrlIn.resp _ _ h)))))
theorem steady_agree {x y : Ram} (h : AgreeM x y) (s : Steady x) : Steady y := by
  have k := still_ms.resp _ _ (still_ctrlIn.resp _ _ h)
  have g {i : UInt16} (hi : Mcell i = true) := k i hi
  refine ⟨by rw [← h 0x1D (by decide)]; exact s.state, ?_⟩
  exact ⟨by rw [← g (i := 0x1D) (by decide)]; exact s.walks.state, (g (by decide)).symm.trans s.walks.size, (g (by decide)).symm.trans s.walks.spring,
    (g (by decide)).symm.trans s.walks.dry, by rw [← g (i := 0x9F) (by decide)]; exact s.walks.vertical⟩

/-- One call deeper the stack is written two cells further down. Seen from a state that differs only there, the stretch is one of `Stepped`. -/
theorem Autoed.stepped {r r' : Ram} (h : Autoed r r') : ∃ q : Ram, (∀ i, i ≠ 0x1ED → i ≠ 0x1EE → q i = r i) ∧ Stepped q r' := by
  let q : Ram := fun i => if i = 0x1ED ∨ i = 0x1EE then r' i else r i
  have e (i : UInt16) (h1 : i ≠ 0x1ED) (h2 : i ≠ 0x1EE) : q i = r i := by simp only [q, h1, h2, or_self, ite_false]
  have ag : AgreeM q r := fun i hi => e i (by rintro rfl; revert hi; decide) (by rintro rfl; revert hi; decide)
  refine ⟨q, e, fun a lt ha => ?_, ⟨(e _ (by decide) (by decide)).trans h.dry.swim, (e _ (by decide) (by decide)).trans h.dry.spring⟩, fun s => ?_⟩
  · by_cases h1 : a = 0x1ED ∨ a = 0x1EE
    · simp only [q, h1, ite_true]
    · rw [e a (fun x => h1 (.inl x)) (fun x => h1 (.inr x))]
      have := List.all_eq_true.1 auto_ranges a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, ha] at this
      refine h.same a lt ?_
      have n1 : (a == 0x1ED) = false := beq_eq_false_iff_ne.2 fun x => h1 (.inl x)
      have n2 : (a == 0x1EE) = false := beq_eq_false_iff_ne.2 fun x => h1 (.inr x)
      simpa [n1, n2] using this
  · refine (h.agree (steady_agree ag s)).trans (moveRam_resp ?_)
    exact fun i hi => (ag i hi).symm

#print axioms autoJoint
end Smb.Level.Play

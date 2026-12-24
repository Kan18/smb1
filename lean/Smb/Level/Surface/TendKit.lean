import Smb.Level.Surface.TendStep
import Smb.Level.Surface.GrabFore

/-!
# One frame, whatever he is doing: what stays of the sixth slot, `$723`, `$783` and the loader's place

A frame of `tended` from `$0E` = 8, 9, `$A` or `$C`, wherever he is, however large, and whatever `$747` is. The cuts are those of `GrabFore`; the grab is only marked (`$DE47`), for behind it `$0E` is 4.
Three starts are checked apart (`Phase`): before the pole's flag is there, with it, and behind the star flag's call.
-/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Grab
open Home (loaderCells)

theorem tended_scroll : tended.free Scroll.moved = true := by native_decide
theorem tended_puts : tended.puts sinkCells = true := by native_decide

/-- `$783` is wound up to `$0A` and goes down. -/
def low783 : VS := .set ((List.range 0x19).map Nat.toUInt8)

/-! ## The first half: one check, whatever is in the slots -/

/-- What stays up to the enemies: the slots, which only a power-up out of a block could change, and the loader's place. -/
def slots : List UInt16 := 0x13 :: sixth ++ loaderCells
/-- Up to the grab, or to the fall below the screen. -/
def walks : Follow := { held := 0x723 :: slots, loose := [(0x0E, freeV), (0x746, .set [0]), (0x783, low783)] ++ slotCells }
/-- Behind the grab. -/
def grips : Follow := { held := 0x0E :: slots, loose := [(0x746, .set [0]), (0x783, low783)] ++ slotCells }
/-- Below the screen `$723` gets 1. -/
def sinks : Follow := { held := 0xB5 :: slots, loose := [(0x0E, freeV), (0x746, .set [0]), (0x783, low783), (0x723, .set [1])] ++ slotCells }
/-- `$0E` = 11 (he dies) is left out. `slotCells`: no hammers, only coins out of blocks; nothing else touches him on the pole. -/
def start (vs : List UInt8) : Cells := [(0x0E, .set vs), (0x746, .set [0]), (0x783, low783)] ++ slotCells
theorem seen_all : (allBytes.all fun u => !(gAt tended.G 0xB5).mem u || seenC.any fun l => l.all fun d => d.2.mem u) = true := by native_decide
def seesT : Joint tended := (forkJoint tended tended_limits 0xDC64 seenC fun r m => by
  have h := List.all_eq_true.1 seen_all _ (Play.mem_allBytes (r 0xB5))
  simp only [m.glob 0xB5, Bool.not_true, Bool.false_or, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  have e := List.all_eq_true.1 seenC_only l hl
  simp only [List.all_eq_true, beq_iff_eq] at e
  exact ⟨l, hl, fun d hd => by rw [e d hd]; exact h d hd⟩).atLevel 0xF5
/-! The climbing code, from the touch of the pole (`$DE47`) to its `rts` (`$DEBC`): `$0E` is 4 behind it. -/
def takeW : List (UInt16 × UInt16) := (0x6D, 0x6D) :: grabW
def takeFam : List Family := [⟨takeW, [⟨[(0x0E, modes)], [[(0x0E, .set [4])]]⟩, ⟨[(0x0E, modes), (0x13, .set [0])], [[(0x0E, .set [4]), (0x13, .set [0])]]⟩]⟩]
theorem take_ok : tended.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 takeFam = true := by native_decide
/-- He has taken the pole. -/
structure Takes (r r' : Ram) : Prop where
  on : r' 0x0E = 4
  /-- It empties the slots of bullets (kind `$33`), so the fifth may change, but not from free. -/
  five : r 0x13 = 0 → r' 0x13 = 0
  same : ∀ a, a < 0x800 → inRanges takeW a = false → r' a = r a
attribute [local irreducible] tended in
def takeT : Joint tended where
  cut := {
    pc := 0xDE47
    pre := fun b => b.s == 0xF5 && b.p.sub (.set flags) && low b && (known tended.G b 0x0E).sub modes
    after := fun b => [pastBox b 0xDEBC takeW [(0x0E, .set [4])]] }
  eff := Takes
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xDE47 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have m0 : modes.mem (c.p.ram 0x0E) = true := VS.sub_sound h4 (known_mem hh 0x0E)
    have one := reached take_ok (List.mem_singleton.2 rfl) List.mem_cons_self at_ fl rfl (hasCons m0 hasNil) f.mem
    have fin {c' : Plan.Core} (a : tended.Across 0xDEBC 0xF5 takeW c.p.ram c') (l : ∃ l ∈ [[((0x0E : UInt16), VS.set [4])]], Has l c'.p.ram) (z : c.p.ram 0x13 = 0 → c'.p.ram 0x13 = 0) :
        (∃ y ∈ [pastBox x 0xDEBC takeW [(0x0E, .set [4])]], tended.Fit y c') ∧ Takes c.p.ram c'.p.ram ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
      obtain ⟨l, hl, k⟩ := l
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a k⟩, ⟨by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl), z, a.same⟩, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    by_cases z : c.p.ram 0x13 = 0
    · have two := reached take_ok (List.mem_singleton.2 rfl) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) at_ fl rfl (hasCons m0 (hasCons (d := (0x13, .set [0])) (by simp [VS.mem, z]) hasNil)) f.mem
      refine ((Thru.both (b := 0xDEBC) one two List.mem_cons_self (fun _ q => q.1.here.pc) fun _ q => q.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
      rintro c' ⟨⟨a, l⟩, _, l2, hl2, k⟩
      obtain rfl := List.mem_singleton.1 hl2
      exact fin a l fun _ => by simpa [VS.mem] using k (0x13, .set [0]) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    · exact (one.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' ⟨a, l⟩ => fin a l fun h => absurd h z

/-- Below the screen. -/
def deep : List Cells := Grab.goneC.drop 1

def head : List (Station tended) :=
  [(.must, pauseJoint tended tended_limits, walks), (.gate, markJointAt tended tended_limits 0x8175, walks), (.opt, scrollJoint tended tended_limits tended_scroll, walks),
    (.opt, seesT, walks), (.opt, sinkJoint tended tended_limits tended_puts, walks), (.opt, takeT, grips),
    (.opt, factJoint tended tended_limits 0xB181 deep, sinks)]
/-- At the enemies. With `$746` = 0 the star flag's routine sets no fireworks off; they would come into a free slot. -/
def freeE : Cells := [(0x0E, freeV), (0x746, .set [0]), (0x783, low783)]
def gripE : Cells := [(0x0E, .set [4]), (0x746, .set [0]), (0x783, low783)] ++ slotCells
def ends : List Box := [tailAt 0xAEF6 (midBox freeE []).cells, tailAt 0xAEF6 (midBox gripE []).cells]
def tracks (l : List UInt16) : String := String.join (l.map fun (a : UInt16) => "track " ++ Bed.hex a.toNat ++ "\n")
/-- `splity`: the slot of a coin out of a block is known one by one where it is filled. -/
def headH : String := Grab.headH ++ "\nsplity bb54 bb79\n" ++ tracks [0x783, 0x723, 0xB5, 0x13, 0x14, 0x1B, 0xD4]
def headOk (vs : List UInt8) : Bool := tended.tripOk headH (some (0xAEF6, ends)) none walks (cuts2 head) [gateBox (start vs)] []
def watch : List UInt16 := 0x0E :: 0x746 :: 0x783 :: 0x723 :: 0x30 :: 0x31 :: 0x32 :: slots

/-! ## The second half: whoever does not hold the pole, by what is in the slots -/

/-- What is known of the slots in front, and what of them is followed: before the pole's flag is there, with it, and behind the call that puts the star flag somewhere. -/
structure Phase where
  st : Cells
  held : List UInt16
def before : Phase := ⟨[(0x13, .set [0])], [0x13]⟩
def between : Phase := ⟨[(0x13, .set [0]), (0x14, .set [1, 2]), (0x1B, .set [0x30])], 0x13 :: sixth⟩
def behind : Phase := ⟨[(0x14, .set [1, 2]), (0x1B, .set [0x30])], sixth⟩

/-- Behind the enemies' turns he is still not on the pole. A cut there and not in their routines, for a cut inside a turn makes the check forget which slot it is. -/
def freeT : Joint tended := altJoint (markJointAt tended tended_limits 0xAF32) [[(0x0E, freeV)]]
namespace Phase
variable (P : Phase)
/-- Up to the loader, and behind it. -/
def to : Follow := { held := 0x723 :: 0xB5 :: P.held ++ loaderCells, loose := freeE }
def rest : Follow := { held := 0x723 :: 0xB5 :: 0x13 :: sixth ++ loaderCells, loose := freeE }
def cells : Cells := (midBox (sorted (freeE ++ P.st)) []).cells
def tailJ : List (Station tended) := [(.must, freeT, P.to), (.must, callJ, rest)]
def tailH : String := Grab.tailH ++ "\n" ++ tracks (0x783 :: 0x723 :: 0xB5 :: 0x746 :: 0x6CB :: P.held)
def tailOk : Bool := tended.tripOk P.tailH none none P.to (cuts2 P.tailJ) [tailAt 0xAEF6 P.cells] []
end Phase

/-! ## The second half on the pole: he stays there, or is dead -/

theorem last_need (r : Ram) (h : Bed.Tail r) : ∃ cs, tended.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 tended_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨tail1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨tail2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2
/-- The loader, of which only `$0E` is wanted. -/
def loadT : Joint tended := loadJointIn tended tended_limits Bed.Tail last_need tended_loads [0x0E] (by native_decide)
def onPole : Follow := { held := loaderCells, loose := [(0x0E, .set [5, 0xB])] }
def poleJ : List (Station tended) := [(.must, loadT, onPole)]
def gripOk : Bool := tended.tripOk (Grab.tailH ++ "\n" ++ tracks [0x30, 0x31, 0x32, 0x1D, 0x746, 0x6CB]) none none onPole (cuts2 poleJ) [tailAt 0xAEF6 (midBox gripE []).cells] []

end Smb.Level.Surface.Tend

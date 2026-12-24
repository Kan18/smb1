import Smb.Level.Play.BounceRun
import Smb.Level.Play.HeldCut
import Smb.Level.Play.ClockArea

/-!
# A strike puts a slot on its way

`PlayerHeadCollision`, from `$BCED` to its `rts` at `$BD83`, run as one stretch. Slot `$3EE` is set: a block that bounces (state `$11`, speed `$FE`), or the pieces of a brick (`$12`, speed `$FA`), with no
force and at a height that is a multiple of 16. The other slot stays as it is, and so do the loader's task, the enemies' kinds and the timer (`steadyL`). `SetNow.life`: behind it the slot struck has `Life`.
Which tiles he can hit, and where, is the level's business: the cases take it as `spots`. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def other (k : Two) : Two := if k = 0 then 1 else 0
/-- The cells of a slot that count. -/
def slotLs : List UInt16 := [0x26, 0xA8, 0xBE, 0xD7, 0x43C, 0x3EC]
/-- What a strike has nothing to do with: the kinds in the enemies' slots, their numbers' times, the loader's task, the end's task, the timer. -/
def steadyL : List UInt16 := [0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x12C, 0x12D, 0x12E, 0x12F, 0x130, 0x131, 0x71F, 0x746, 0x7F8, 0x7F9, 0x7FA]

/-- The block that bounces; the pieces. -/
def hopNow : Spot := ⟨[0x11], 0xFE, none, lows 0, 0⟩
def burstNow : Spot := ⟨[0x12], 0xFA, some 1, lows 0, 0⟩
def SetNow (k : Two) (r : Ram) : Prop := hopNow.At k r ∨ burstNow.At k r

theorem now_table : ((spots bounceN).any hopNow.sub && (spots pieceN).any burstNow.sub) = true := by native_decide
theorem SetNow.life {k : Two} {r : Ram} (h : SetNow k r) : Life k maxRuns r := by
  have t := now_table
  simp only [Bool.and_eq_true, List.any_eq_true] at t
  obtain ⟨⟨s, hs, a⟩, ⟨s', hs', b⟩⟩ := t
  rcases h with h | h
  · exact .inr ⟨bounceN, by decide, s, hs, h.sub a⟩
  · exact .inr ⟨pieceN, Nat.le_refl _, s', hs', h.sub b⟩

/-- No points are waiting, and the slots of the misc objects are in their range. -/
def quietC : Cells := addends.map (fun a => (a, .set [0])) ++ slots.map fun a => (a, slotBound)

/-- One case: his size `z`, the slot `k`. `at_` is what is known of the tile's place. -/
def setCase (keep : List UInt16) (tiles : List UInt8) (at_ : Cells) (z : UInt8) (k : Two) : HCase where
  a := .set tiles
  held := slotLs.map (nth · (other k)) ++ steadyL ++ keep
  pre := byAddr (at_ ++ quietC ++ [(0xB5, .set [1]), (0x754, .set [z]), (0x3EE, .set [k.val.toUInt8])])
  posts := [hopNow, burstNow].map fun s => s.cells k ++ quietC
def setCases (keep : List UInt16) (tiles : List UInt8) (at_ : Cells) : List HCase :=
  ([0, 1] : List UInt8).flatMap fun z => ([0, 1] : List Two).map fun k => setCase keep tiles at_ z k

/-- What a frame learns from a strike. -/
structure Struck (r r' : Ram) : Prop where
  now : ∃ k, SetNow k r' ∧ ∀ a ∈ slotLs, r' (nth a (other k)) = r (nth a (other k))
  same : ∀ a ∈ steadyL, r' a = r a
  quiet : ∀ d ∈ quietC, d.2.mem (r' d.1) = true

theorem other_cases (k : Two) : ∀ j, j = k ∨ j = other k := by revert k; decide

/-- **Both slots have `Life` behind a strike.** -/
theorem Struck.life {r r' : Ram} (s : Struck r r') (l : ∀ k, Life k maxRuns r) : ∀ k, Life k maxRuns r' := by
  obtain ⟨k, n, o⟩ := s.now
  intro j
  rcases other_cases k j with rfl | rfl
  · exact n.life
  · exact (l _).congr fun a ha => o a (by revert a; decide)

theorem took_struck {keep : List UInt16} {ts : List (List UInt8 × Cells)} {r r' : Ram} (t : Took (ts.flatMap fun p => setCases keep p.1 p.2) r r') : Struck r r' := by
  obtain ⟨q, hq, _, ⟨l, hl, post⟩, same⟩ := t
  obtain ⟨p, _, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨z, _, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
  have at_ : s.At k r' := fun d hd => post d (List.mem_append_left _ hd)
  refine ⟨⟨k, ?_, fun a ha => same _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩)))⟩, fun a ha => same a (List.mem_append_left _ (List.mem_append_right _ ha)),
    fun d hd => post d (List.mem_append_right _ hd)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inl at_
  · exact .inr at_

/-- What a box must know in front of a strike. That no points wait (`quietC`) is asked of the frame. -/
def setWant (ts : List (List UInt8 × Cells)) : List (VS × Cells) := ts.map fun p => (.set p.1, p.2 ++ [(0xB5, .set [1])])
def bitsKnown (g : Global) : Bool := (gAt g 0x754).sub (.set [0, 1]) && (gAt g 0x3EE).sub (.set [0, 1])
def setHints : String := "\ntrack 26 27\ntrack a8 ab\ntrack be bf\ntrack d7 d8\ntrack 43c 43f\ntrack b5\ntrack 30 32\nsplitcr 26 bced be70\nsplitcr 27 bced be70\npin 133 139\ntrack 133 139\n"

variable {A : Area}
def _root_.Smb.Level.Play.Area.setOk (A : Area) (hints : String) (keep : List UInt16) (ts : List (List UInt8 × Cells)) : Bool :=
  A.heldOk (hints ++ setHints) 0xBCED 0xBD83 0xF3 (ts.flatMap fun p => setCases keep p.1 p.2)

/-- The cut around a strike. `$F5` is the level of the routine around it. -/
def strikeJoint (A : Area) {hints : String} {keep : List UInt16} {ts : List (List UInt8 × Cells)} (ok : A.setOk hints keep ts = true) (bits : bitsKnown A.G = true)
    (hc : heldCommon (ts.flatMap fun p => setCases keep p.1 p.2) keep quietC = true) : Joint A :=
  heldJoint A ok 0xF5 (setWant ts) quietC keep quietC hc fun r m calm w hw a ha hr => by
    simp only [bitsKnown, Bool.and_eq_true] at bits
    have hz : r 0x754 ∈ ([0, 1] : List UInt8) := by simpa [VS.mem] using VS.sub_sound bits.1 (m.glob _)
    have hk : r 0x3EE ∈ ([0, 1] : List UInt8) := by simpa [VS.mem] using VS.sub_sound bits.2 (m.glob _)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    obtain ⟨k, ek⟩ : ∃ k : Two, r 0x3EE = k.val.toUInt8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e
      · exact ⟨0, e⟩
      · exact ⟨1, e⟩
    refine ⟨setCase keep p.1 p.2 (r 0x754) k, List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨_, hz, List.mem_map.2 ⟨k, two_mem k, rfl⟩⟩⟩, ha, fun d hd => ?_⟩
    rcases List.mem_append.1 (byAddr_mem.1 hd) with hd | hd
    · exact (List.mem_append.1 hd).elim (fun hd => hr d (List.mem_append_left _ hd)) (calm d)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact hr _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      · exact one_mem.2 rfl
      · exact one_mem.2 ek

#print axioms Struck.life
#print axioms strikeJoint
end Smb.Level.Play.Bounce

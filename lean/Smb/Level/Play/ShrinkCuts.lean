import Smb.Level.Play.StandCuts
import Smb.Level.Play.IdleHints
import Smb.Level.Play.Checks
import Smb.Level.Play.HoleCut
import Smb.Level.Play.SeeCuts
import Smb.Level.Play.TripHints

/-!
# A hurt Mario while the picture shrinks: the cuts

`$0E` = `$A` (hurt) and `$70B` = 1 (his size changes) in the frame's first half, from the pause test to the enemies. His routine runs without the movement (`sizeJoint`, exact), and then the collision with
the blocks. What the collision can do to his height and vertical speed has a cut each: a ceiling (`$DCF2`: `$9F` = 1), a block hit from below (`$BDA2`: 0), a brick broken (`$BE0F`: `$FE`), all three
only on the way up; a landing (`$DD47`: `$CE` down to its row, `$9F` = `$433` = `$1D` = 0, or into a pipe, `$0E` = 3); the push out of a wall (`$DF4B`); the pole (`$DE47`: `$0E` = 4). The other cuts
only split the check. All in the area `passing`, so nothing here is about one level.
-/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle

def mark (pc : UInt16) : Joint passing := markJointAt passing passing_limits pc

/-! ## His routine -/

theorem size_ok : passing.stretchAt frameHints [0xA] [(0x70B, .set [1])] = true := by native_decide
def sizeJ : Joint passing := sizeJoint passing passing_limits [0xA] size_ok

/-! ## Stores to `$9F` on the way up -/

def upC : Cells := [(0x9F, bytes (0x80 ≤ ·))]
def zeroC : Cells := [(0x9F, .set [0])]
def downC : Cells := [(0x9F, bytes fun u => 1 ≤ u && u < 0x80)]
def upFam (w : List (UInt16 × UInt16)) (v : UInt8) : List Family := [⟨w, [⟨upC, [[(0x9F, .set [v])]]⟩]⟩]
def setJ {x : VS} {pc e : UInt16} {s v : UInt8} {w : List (UInt16 × UInt16)} (h : passing.familiesOk "" x pc e s (upFam w v) = true)
    (hf : familiesFit (upFam w v) w [[(0x9F, .set [v])]] = true) (hw : saved.all (fun a => !inRanges w a) = true) : Joint passing :=
  stretchJoint passing h w upC [[(0x9F, .set [v])]] hf hw (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
def one9F : List (UInt16 × UInt16) := [(0x9F, 0x9F)]
def blockW : List (UInt16 × UInt16) := [(0x60, 0x61), (0x9F, 0x9F), (0x43C, 0x43D)]
theorem ceiling_ok : passing.familiesOk "" .top 0xDCF2 0xDCF6 0xF5 (upFam one9F 1) = true := by native_decide
theorem block_ok : passing.familiesOk "" (.set [0, 1]) 0xBDA2 0xBDAB 0xF1 (upFam blockW 0) = true := by native_decide
theorem brick_ok : passing.familiesOk "" .top 0xBE0F 0xBE13 0xF1 (upFam one9F 0xFE) = true := by native_decide
def ceilingJ : Joint passing := setJ ceiling_ok (by native_decide) (by decide)
def blockJ : Joint passing := setJ block_ok (by native_decide) (by decide)
def brickJ : Joint passing := setJ brick_ok (by native_decide) (by decide)
/-- The start of the collision proper: from here to the block or the ceiling the sign of `$9F` is known. -/
def signJ : Joint passing := altJoint (mark 0xDC64) [upC, zeroC, downC]

/-! ## The landing -/

/-- What `HandlePipeEntry` and the landing write besides: scratch, `$0E`, sounds, his colours, the stomp counter. -/
def landW : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x9F, 0x9F), (0xCE, 0xCE), (0xFC, 0xFF), (0x1E0, 0x1F5), (0x3C4, 0x3C4), (0x433, 0x433), (0x484, 0x484), (0x6DE, 0x6DE), (0x750, 0x752), (0x75C, 0x760)]
def rested : Cells := [(0x1D, .set [0]), (0x9F, .set [0]), (0x433, .set [0])]
def landHints : String := headHints ++ "\nreads dee8 e\nsplitcb e dd47 df30 4\n"
def landFam : List Family := [⟨landW, (List.range 0xCF).map fun n =>
  ⟨[(0x0E, .set [0xA]), (0xCE, .set [n.toUInt8])], [3, 0xA].map fun g => [(0x0E, .set [g]), (0x1D, .set [0]), (0x9F, .set [0]), (0xCE, .set [n.toUInt8 &&& 0xF0]), (0x433, .set [0])]⟩⟩]
theorem land_ok : passing.familiesOk landHints .top 0xDD47 0xDD5E 0xF5 landFam = true := by native_decide
/-- A landing, from a height below `$CF` (`$DCFA` compares it); or he goes into a pipe. -/
def landJ : Joint passing := stretchJoint passing land_ok landW [(0x0E, .set [0xA]), (0xCE, bytes (· < 0xCF))] ([3, 0xA].map fun g => (0x0E, .set [g]) :: rested) (by native_decide) (by decide) (fun _ => True)
  fun r _ _ k => by
    have hc := mem_bytes.1 (k (0xCE, bytes (· < 0xCF)) (by simp))
    simp only [decide_eq_true_eq] at hc
    refine ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨(r 0xCE).toNat, List.mem_range.2 (UInt8.lt_iff_toNat_lt.1 hc), rfl⟩, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact k _ (by simp)
    · rw [List.mem_singleton.1 hd]; simp [VS.mem]

/-! ## The wall, and the pole -/

theorem push_ok : passing.pushOk = true := by native_decide
def pushJ : Joint passing := pushJoint passing passing_limits push_ok
def poleW : List (UInt16 × UInt16) := [(0, 0), (0x0E, 0x0E), (0x33, 0x33), (0xFC, 0xFC), (0x10F, 0x10F), (0x1E0, 0x1F5), (0x70F, 0x70F), (0x713, 0x713), (0x723, 0x723)]
def poleFam : List Family := [⟨poleW, [⟨[(0x0E, .set [3, 0xA])], [[(0x0E, .set [4])]]⟩]⟩]
theorem pole_ok : passing.familiesOk headHints .top 0xDE47 0xDE77 0xF5 poleFam = true := by native_decide
/-- He takes hold of the pole (`$DE47` to `$DE77`). -/
def poleJ : Joint passing := stretchJoint passing pole_ok poleW [(0x0E, .set [3, 0xA])] [[(0x0E, .set [4])]] (by native_decide) (by decide) (fun _ => True) fun _ _ _ h =>
  ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-! ## What is in a block: a coin, a power-up. The writes are in the area's relations 8 and 4, so the checks start from their rows. -/

def powerNew : Cells := [(0x14, .set [1]), (0x1B, .set [0x2E])]
def powerFam : List Family := [⟨powerWrites, passing.rels[4]!.rows.map fun row => ⟨sorted row, [powerNew]⟩⟩]
def powerR : String := frameHints ++ "\ntrack 14\ntrack 1b\ntrack 72c\nforkrel bc49 4\n"
theorem power_ok : passing.familiesOk powerR (.set [0, 1]) 0xBC49 0xBC66 0xF1 powerFam = true := by native_decide
theorem rels_many : 8 < passing.rels.size := by native_decide
def powerJ : Joint passing :=
  (stretchJoint passing power_ok powerWrites [] [powerNew] (by native_decide) (by decide) (fun _ => True) fun r m _ _ => by
    obtain ⟨row, hr, h⟩ := (m.rel 4 (Nat.lt_trans (by decide) rels_many)).1
    exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨row, hr, rfl⟩, fun d hd => h d (mem_sorted hd)⟩).atLevel 0xF5
def coinJ : Joint passing := (altJoint (mark 0xBB4E) passing.rels[8]!.rows).atLevel 0xF5
theorem coin_need (r : Ram) : coinJ.need r := ⟨trivial, fun r' m _ => (m.rel 8 rels_many).1⟩

/-! ## Below the screen -/

theorem hole_ok : passing.puts holeCells = true := by native_decide
def holeJ : Joint passing := holeJoint passing passing_limits hole_ok

/-- `$0E` := 6 is set only behind the scroll lock `$723` = 1. -/
def deepJ : Joint passing := factJoint passing passing_limits 0xB1B6 [[(0x723, .set [1])]]

/-! ## Drawing him, and the count of the picture -/

theorem rel_ok : passing.puts relCells = true := by native_decide
theorem see_ok : passing.puts seeCells = true := by native_decide
theorem anim_ok : passing.puts animCells = true := by native_decide
def relJ : Joint passing := relJoint passing passing_limits rel_ok
def seeJ : Joint passing := seeJoint passing passing_limits see_ok
def animJ : Joint passing := animJoint passing passing_limits anim_ok

/-! ## What is followed -/

/-- His task, the two counts, his size, the frame counter, his place on the screen when he was last drawn, and the game timer's stage and first digit. -/
def tells : List UInt16 := [0x0E, 0x747, 0x70B, 0x70D, 0x754, 0x09, 0x755, 0x746, 0x7F8]
def still : List UInt16 := tells ++ standing
/-- Up to the count. -/
def idleM : Follow := { held := 0x0E :: 0x70B :: 0x70D :: 0x754 :: 0x755 :: standing ++ ruhe }
def stillM : Follow := { held := still }
/-- In the collision `$490`, `$784` (a block bounces) and `$6DE` (he touches a pipe's side) are not followed; `$1D` is set at its start to 1 or 2. -/
def core : List UInt16 := standing.filter fun a => ![0x1D, 0x490, 0x784, 0x6DE].contains a
def flyM : Follow := { held := tells ++ core, loose := [(0x1D, .set [1, 2])] }
/-- From the test of his feet on. -/
def feetM : Follow := { held := 0x1D :: tells ++ core }
/-- On the pole: he turns, and is put beside it. -/
def gripM : Follow := { held := tells ++ core.filter fun a => ![0x33, 0x57, 0x6D, 0x86, 0x400, 0x705, 0x70F, 0x713, 0x723].contains a }
/-- Below the screen. -/
def deepM : Follow := { held := 0x1D :: tells.filter (· != 0x0E) ++ core, loose := [(0x0E, .set [6])] }
/-- While he is drawn. -/
def drawM (l : List UInt16) : Follow := { held := l ++ still }
/-- The same while the picture does not count: `$70D` is not followed. -/
def calmM (l : List UInt16) : Follow := { held := l ++ still.filter (· != 0x70D) }

/-! ## Boxes between the pieces -/

def bodyC : Cells := [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0, 6])]
/-- The return address of his routine. -/
def homeC : Cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])]
def box (pc : UInt16) (s : UInt8) (l : Cells) : Box := { extEntry pc s with cells := sorted (l ++ bodyC) }

/-- Between two pieces of the frame. -/
structure Mid (pc : UInt16) (s : UInt8) (l : Cells) (c : Plan.Core) : Prop where
  here : At pc s c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : passing.Mem c.p.ram
  cells : ∀ d ∈ l ++ bodyC, d.2.mem (c.p.ram d.1) = true

theorem Mid.fit {pc : UInt16} {s : UInt8} {l : Cells} {c : Plan.Core} (h : Mid pc s l c) : passing.Fit (box pc s l) c :=
  ⟨h.here.code, h.here.nmiOff, ⟨h.here.pc, h.here.sp, rfl, rfl, rfl, flags_mem _ h.flags, h.here.i, h.here.bad, fun d hd => h.cells d (mem_sorted hd), h.mem.glob, fun _ _ => rfl⟩, h.mem⟩

/-- `sorted` drops nothing where no cell is named twice. -/
def plainly (l : Cells) : Bool := (l ++ bodyC).all fun d => (sorted (l ++ bodyC)).any fun e => e.1 == d.1 && e.2.sub d.2

theorem Mid.of_fit {pc : UInt16} {s : UInt8} {l : Cells} {c : Plan.Core} (hp : plainly l = true) (f : passing.Fit (box pc s l) c) : Mid pc s l c :=
  ⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.mem, fun d hd => by
    obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 hp d hd)
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    rw [← k.1]; exact VS.sub_sound k.2 (f.hold.cells e he)⟩

/-- More is known. -/
theorem Mid.with {pc : UInt16} {s : UInt8} {l l' : Cells} {c : Plan.Core} (h : Mid pc s l c) (k : ∀ d ∈ l', d.2.mem (c.p.ram d.1) = true) : Mid pc s l' c :=
  ⟨h.here, h.flags, h.mem, fun d hd => (List.mem_append.1 hd).elim (k d) fun e => h.cells d (List.mem_append_right _ e)⟩

/-- **One piece**, from box to box. -/
theorem leg {hints : String} {pc pc' : UInt16} {s s' : UInt8} {l l' : Cells} {m : Follow} {js : List (Station passing)}
    (ok : passing.tripOk hints (some (pc', [box pc' s' l'])) none m (cuts2 js) [box pc s l] [] = true) (hp : plainly l' = true)
    (no : ∀ e ∈ effs2 js, e.1 ≠ .gate) (free : ∀ j ∈ js, ∀ r, j.2.1.need r) {c : Plan.Core} (h : Mid pc s l c) :
    Thru passing.spec [] c fun c' => Mid pc' s' l' c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram c'.p.ram := by
  refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) h.fit (Needs2.trivial free _))).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact (Trip.not_whole t no).elim
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨.of_fit hp f, same, t⟩

/-- `leg`, with hints for each part. -/
theorem legH {hints : Nat → String} {n : Nat} {pc pc' : UInt16} {s s' : UInt8} {l l' : Cells} {m : Follow} {js : List (Station passing)}
    (ok : passing.tripOkH hints (some (pc', [box pc' s' l'])) n none m (cuts2 js) [box pc s l] [] = true) (hp : plainly l' = true)
    (no : ∀ e ∈ effs2 js, e.1 ≠ .gate) (free : ∀ j ∈ js, ∀ r, j.2.1.need r) {c : Plan.Core} (h : Mid pc s l c) :
    Thru passing.spec [] c fun c' => Mid pc' s' l' c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Trip false true m (effs2 js) c.p.ram c'.p.ram := by
  refine (Thru.drop (Area.tripH passing_limits (Area.routine passing_loader) js _ _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) h.fit (Needs2.trivial free _))).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact (Trip.not_whole t no).elim
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨.of_fit hp f, same, t⟩

/-- **The last piece**, to the end of the body. -/
theorem last_leg {hints : String} {pc : UInt16} {s : UInt8} {l : Cells} {m : Follow} {js : List (Station passing)}
    (ok : passing.tripOk hints none none m (cuts2 js) [box pc s l] [] = true) (free : ∀ j ∈ js, ∀ r, j.2.1.need r) {c : Plan.Core} (h : Mid pc s l c) :
    Thru passing.spec [] c (passing.Ran (Trip true true m (effs2 js)) c.p.ram) := by
  refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) h.fit (Needs2.trivial free _))).mono fun c' T => ?_
  cases T with
  | done a b d e s t => exact ⟨a, b, d, e, s, t⟩
  | fit l e => cases e

/-! ## The pieces -/

/-- What is known behind the count while he is hurt and `$747` is at `$C9` to `$EF`. -/
def hurtC (u : List UInt8) : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xC9 0xEF)), (0x70B, .set u)]
/-- The same before the count. -/
def shrinkC (u : List UInt8) : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xCA 0xF0)), (0x70B, .set u)]
def groundC : Cells := [(0x1D, .set [0, 1, 2])]
/-- The pause test and the count. A paused frame does nothing more. -/
def frontJs (m : Follow) : List (Station passing) := [(.must, pauseJoint passing passing_limits, idleM), (.gate, ticking, m)]
def frontOk (hints : String) (st : Cells) (m : Follow) (pc : UInt16) (s : UInt8) (l : Cells) : Bool :=
  passing.tripOk hints (some (pc, [box pc s l])) none idleM (cuts2 (frontJs m)) [gateBox (Idle.early :: st)] []

/-- The collision with the blocks. Marks split it: a coin on top of a block (`$BE33`), a coin in a block (`$BB4E`), his feet (`$DCF8`), a coin at his head or feet (`$DE05`), his sides (`$DD60`). -/
def hitJs : List (Station passing) :=
  [(.opt, signJ, flyM), (.opt, ceilingJ, flyM), (.opt, (mark 0xBE33).atLevel 0xF5, flyM), (.opt, blockJ, flyM), (.opt, coinJ, flyM), (.opt, powerJ, flyM), (.opt, brickJ, flyM),
    (.opt, mark 0xDCF8, feetM), (.opt, landJ, feetM), (.opt, (mark 0xDE05).atLevel 0xF5, feetM), (.opt, (mark 0xDD60).atLevel 0xF5, feetM), (.opt, pushJ, feetM), (.opt, poleJ, gripM)]
/-- At his sides the block's row can be `$D0`, one below the second buffer. In column 0 that is `$6A0`, the loader's column: never a coin. So the row and the column stay with the tile up to the store at `$DE20`. -/
def sideHints : String := "
splita e408 e408
psplita 9be1
splitcb 6 e40b e431 d0 d1
splitcb 6 dd60 de30 d0 d1
splitcb 6 debd dfb8 d0 d1
splitcb 2 e41a e431 d0
splitcb 2 dd60 de30 d0
splitcb 2 debd dfb8 d0
psplit de1c 2
inline dfa1
inline df9a
inline debd
inline dedd
inline dfb0
"
def frontHints : String := goingHints ++
  "\ntrack 9f\nsplitcb 1d dc64 dc86 1 2 3\nsplitcb 9f dc64 dcf5 1 80\nreads dee8 0-1 b e 86 6d6 757 75d 340\nsplitcb eb dc64 dd5c 7 e\npsplity e3e8\nsplitcb 1f0 be1f be40 50\nforkrel bb4e 8\n"
/-- The part behind the eleventh station, his sides, has `sideHints` too; a coin there is no cut. -/
def hitHints (n : Nat) : String := if n = 11 then frontHints ++ sideHints else frontHints
/-- Behind the collision. -/
def doneC (u : List UInt8) : Cells := (0x0E, .set [3, 4, 0xA]) :: (0x747, bytes (within 0xC9 0xEF)) :: (0x70B, .set u) :: homeC
def deepJs : List (Station passing) := [(.opt, holeJ, feetM), (.opt, deepJ, deepM)]

/-- At the enemies, interrupted: they do not touch him. `$0E` is 3, 4 or 6 where the collision has just set it. -/
def sleepC (l : Cells) : Cells := (0x0E, .set [3, 4, 6, 9, 0xA, 0xC]) :: (0x70B, .set [0, 1]) :: (0x747, bytes (within 0xC1 0xFE)) :: l

/-- He is drawn: always when the frame counter is even; when it is odd, not while he blinks. He is drawn twice when he throws a fireball. -/
def evenJs (m : List UInt16 → Follow) : List (Station passing) := [(.each, relJ, m [0x3AD]), (.each, seeJ, m [0x3AD]), (.opt, seeJ, m [])]
def oddJs (m : List UInt16 → Follow) : List (Station passing) := [(.each, relJ, m [0x3AD]), (.opt, seeJ, m [0x3AD]), (.opt, seeJ, m [])]
/-- In every fourth frame the picture's count goes up. -/
def dueJs : List (Station passing) := [(.each, relJ, drawM [0x3AD]), (.each, animJ, drawM [0x3AD]), (.each, seeJ, drawM [0x3AD]), (.opt, seeJ, drawM [])]
def oddly (u : UInt8) : Bool := u &&& 1 == 1
def evenly (u : UInt8) : Bool := u &&& 1 == 0
def twice (u : UInt8) : Bool := u &&& 1 == 0 && u &&& 3 != 0
def lookC (p : UInt8 → Bool) (z : List UInt8) : Cells := [(9, bytes p), (0x0E, .set [3, 4, 6, 9, 0xA, 0xC]), (0x70B, .set z), (0x747, bytes (within 0xC1 0xFE))]
def lookOk (js : List (Station passing)) (p : UInt8 → Bool) (z : List UInt8) (m : Follow) : Bool :=
  passing.tripOk sizeHints (some (0xAF19, [box 0xAF19 0xF9 []])) none m (cuts2 js) [box 0xAF10 0xF9 (lookC p z)] []

/-- The rest of the frame: the blocks, the game timer, the level loader. -/
def restJs (m : Follow) : List (Station passing) :=
  [(.opt, forkJoint passing passing_limits 0xB764 clockAlts clock_cover, m), (.opt, runJoint.rooted 0xF7, m), (.opt, mark 0xAF38, m)]
def restSt (e : List UInt8) : Cells := [Idle.hundreds, Idle.early, (0x0E, .set e), (0x70B, .set [0, 1]), (0x747, bytes (within 0xC1 0xFE))]
/-- The flag comes down, and `$0E` gets 5. -/
def flagM : Follow := { held := still.filter (· != 0x0E), loose := [(0x0E, .set [4, 5])] }
/-- Behind the end of an interruption only `$70B` is followed: he can be hit again. -/
def onlyM : Follow := { held := [0x70B, 0x746, 0x7F8] }
/-- Where a change of size begins, and where an interruption ends. -/
def growM : Follow := { held := still.filter fun a => ![0x70B, 0x70D, 0x754].contains a }
def wakeM : Follow := { held := still.filter fun a => ![0x0E, 0x747].contains a }
def beginC : Cells := [(0x70B, .set [1]), (0x70D, .set [0])]
def awakeC : Cells := [(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0])]

end Smb.Level.Play.Shrink

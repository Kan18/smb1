import Smb.Bound.SweepReloadOrder
import Smb.Bound.SweepStream

/-!
# Game over and the title again: the executable checks

Three kinds of masks:

* the game-over screens (`overOk`). The sound cells are one wide set (`tune`) that the sound engine does not leave, so the
  wait for Start or the screen timer is one mask, however long it takes;
* the title load and the menu (`clockOk`). These masks do not tell the clock of the demo, `$7A2` and `$77F`. The check shows
  that only the timer loop, Start and Select write the two. So the clock can be followed by counting;
* a new game or the other player's turn: one sweep into the masks of the load (`pays Reload.rows 0`, see `SweepOver`).
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-! ## The sound engine with any tune -/

/-- Neither the pause sound nor the pause itself is on. This lasts, for only play sets it. -/
def calm : Cells := [(0xFA, .set [0]), (0x7C6, .set [0])]

def flagged (v : UInt8) : VS :=
  .set (regP.elems.filter fun p => (p &&& 2 != 0) == (v == 0) && (p &&& 0x80 != 0) == (v &&& 0x80 != 0))

/-- The instruction at `pc` leaves `v` of `vs` in A. One case for each. -/
def eachCase (pc next : UInt16) (a : VS) (rd : Cells) (vs : List UInt8) : List (Ticket cart) :=
  let b : Box := { pc, s := 0xF8, a, x := .top, y := .top, p := regP, cells := [] }
  let s : Node := ⟨b, paint (Array.replicate 0x7D0 .top) rd⟩
  let h : Patch := ⟨rd.map Prod.fst, [], vs.map fun v => { b with pc := next, a := .set [v], p := flagged v }⟩
  if ok : verify cart s h then [⟨s.view h.rd, h, ok⟩] else []

/-- `LDY $7C7`, for `$7C7` in one of the sets `vs`. One case for each. -/
def partCase (vs : List VS) : List (Ticket cart) :=
  let b : Box := { pc := 0xF6E2, s := 0xF8, a := .set [1], x := .top, y := .top, p := regP, cells := [] }
  let s : Node := ⟨b, paint (Array.replicate 0x7D0 .top) [(0x7C7, vs.foldl VS.join (.set []))]⟩
  let h : Patch := ⟨[0x7C7], [], vs.map fun v => { b with pc := 0xF6E5, y := v, cells := [(0x7C7, v)] }⟩
  if ok : verify cart s h then [⟨s.view h.rd, h, ok⟩] else []

def musicNo : List UInt8 := [0,1,2,4,0x20,0x40,0x80]
/-- The event music here: death, game over, silence, and two more that a play can have left. -/
def eventNo : List UInt8 := [0,1,2,0x20,0x40,0x80]
def areaNo : List UInt8 := [0,1,4,0x40]

/-- The number of the music is taken apart where it is loaded, or the search for the header would not end. -/
def tuneTickets : List (UInt16 × List (Ticket cart)) :=
  [(0xF6E2, partCase [.set [0x12]] ++ partCase [.set [0x32], .set ((List.range 49).map fun i => (i+1).toUInt8)]),
   (0xF694, eachCase 0xF694 0xF696 .top [(0xFC, .set [0x80])] [0x80] ++ eachCase 0xF694 0xF696 .top [(0xFC, .set eventNo)] eventNo),
   (0xF698, eachCase 0xF698 0xF69A .top [(0xFB, .set areaNo)] areaNo),
   (0xF752, eachCase 0xF752 0xF755 .top [(0x7C5, .set areaNo)] areaNo),
   (0xF75D, eachCase 0xF75D 0xF75F (.set areaNo) [] areaNo)]

/-- The sound cells during the game over: the death music, the silence and the game-over music, at any place. A sweep of the
sound engine from here stays in here. -/
def tune : Cells := [
  (0xf0,.set [0,8,16,24,32]),
  (0xf1,.set [0,1,2,4,8,16,32,64,128]),
  (0xf2,.set [0,1,2,4,8,16,32,64]),
  (0xf3,.set [0,1]),
  (0xf4,.set [0,1,4,64]),
  (0xf5,.set [0,1,17,28,37,69,73,75,81,82,114,116,117,157,160,164,176,184,194,200,219,249]),
  (0xf6,.set [0,112,249,250,251,252,253,254]),
  (0xf7,.top),
  (0xf8,.top),
  (0xf9,.top),
  (0xfa,.set [0,1,2,129,130]),
  (0xfb,.set [0,1,4,64]),
  (0xfc,.set [0,1,2,32,64,128]),
  (0xfd,.set [0,1]),
  (0xfe,.set [0,1,2,4,8,16,32,64]),
  (0xff,.set [0,1,2,4,8,16,32,64,128]),
  (0x7b0,.top),
  (0x7b1,.set [0,1,2,32,64,128]),
  (0x7b2,.set [0,1,2,129,130]),
  (0x7b3,.set [0,1,2,3,4,5,6,8,9,10,12,16,18,20,24,27,30,32,36,40,48,54,60,64,80]),
  (0x7b4,.top),
  (0x7b5,.top),
  (0x7b6,.top),
  (0x7b7,.top),
  (0x7b8,.set [0,1,2,3,4,5,6,8,9,10,12,16,18,20,24,27,30,32,36,40,48,54,60,64,80]),
  (0x7b9,.top),
  (0x7ba,.top),
  (0x7bb,.top),
  (0x7bd,.top),
  (0x7be,.top),
  (0x7bf,.top),
  (0x7c0,.top),
  (0x7c1,.set [0,8,16,24,28,32,33,43,45,63,64,68,84,88,104,112,122,164,184]),
  (0x7c4,.set [0,8]),
  (0x7c5,.set [0,1,4,64]),
  (0x7c6,.set [0,1,2,129,130]),
  (0x7c7,below 50),
  (0x7ca,.set [0,148])]

/-- The start of each track of the music engine, and the instruction behind each load of music data. -/
def tracks : List UInt16 := [0xF73A,0xF79E,0xF7BC,0xF7F7,0xF81A,0xF86D,0xF745,0xF786,0xF7CB,0xF827,0xF83C,0xF880]

/-- Behind the silence that every new turn starts with, 2 is over. -/
def silent : List UInt8 := [0,1,0x20,0x40,0x80]

/-- What a track of the music may forget: not the pause, which is decided before. -/
def melody (event : List UInt8) : Cells := (tune.filter fun c => !calm.any (·.1 == c.1)) ++ [(0x7B1, .set event)]

/-- The two cases of a mask of the game over. While the pause is on, the music stands still: the game-over music (2 in
`$7B1`) has not begun. -/
def twoWays (n : Node) : List Node := [⟨n.reg, paint n.g (tune ++ [(0x7B1, .set silent)])⟩, ⟨n.reg, paint n.g (tune ++ calm)⟩]

/-- The end of the game over: the silence is queued. -/
def hushed (n : Node) : List Node := (twoWays n).map fun x => ⟨x.reg, paint x.g [(0xFC, .set [0x80])]⟩

/-- There no register matters, and the sound cells may be anything of `u`. -/
def tuned (u : Cells) (o : Order) : Order := { o with
  memo := fun pc => tracks.contains pc || o.memo pc
  relax := fun s => if tracks.contains s.reg.pc then ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP }, paint s.g (forget (span 0x1F0 9) ++ u)⟩ else o.relax s
  extra := fun pc => match tuneTickets.find? (·.1 == pc) with | some t => t.2 ++ o.extra pc | none => o.extra pc }

/-! ## Search orders -/

/-- The pause branch of the sound engine is held back, so that it does not meet the other. -/
def soundLate (pc : UInt16) (n : Nat) : Nat :=
  if pc == 0xF32E then 1 else if pc == 0xF35D then 2 else if pc == 0xF34B then 50 else
  if 0xF000 < pc then soundPins pc else n

/-- Sprite shuffle, timers and scores do not matter here. -/
def overOrd : Order := { dying with
  memo := fun pc => pc == 0x80F0 || dying.memo pc
  relax := fun s =>
    if s.reg.pc == 0x80F0 then
      ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP }, paint s.g (forget (span 0x780 0x22 ++ span 0x7D7 0x24 ++ [0x747,0x1FA,0x1FB]) ++ scoreDigits)⟩
    else dying.relax s
  pinch := fun pc => if pc == 0x80E7 || pc == 0x80EA || pc == 0x80F0 then 0 else soundLate pc (dying.pinch pc) }

/-- The same without a merge behind the timers: screen texts of different length stay apart. -/
def overText : Order := { overOrd with
  pinch := fun pc => if pc == 0x80E7 then 3 else if pc == 0x80EA then 4 else if pc == 0x80F0 then 6 else soundLate pc 0 }

/-- The title: the copied screen as in `streamed`. -/
def loadOrd : Order := { laterOrd with
  memo := fun pc => pc == 0x8FA1 || pc == 0x8F9E || pc == 0x80F0 || pc == 0x8131 || Stream.memo pc
  relax := fun s => if s.reg.pc == 0x8FA1 || s.reg.pc == 0x8F9E || s.reg.pc == 0x80F0 || s.reg.pc == 0x8131 then laterOrd.relax s else Stream.relax s
  extra := streamed.extra }

def among (rows : List Node) (n : Node) : Bool := rows.any (inside n)

/-! ## The clock of the demo -/

/-- The step from `n` is checked, and writes only cells of `f`. -/
def writesIn (f : UInt16 → Bool) (n : Node) : Bool :=
  let h := n.guess cart
  verify cart n h && h.wr.all f

/-- The step from `n` leaves a value of `v` in `a`. -/
def puts (a : UInt16) (v : VS) (n : Node) : Bool := match advance cart n with
  | some l => l.all fun x => decide (x.g.size > a.toNat) && (gAt x.g a).sub v
  | none => false

def noClock (a : UInt16) : Bool := a != 0x7A2 && a != 0x77F
def isTimer (a : UInt16) : Bool := a == 0x77F || (0x780 ≤ a && a ≤ 0x7A3)

def guarded (ord : Order) (stop : UInt16) (keep : Node → Bool) : Scan :=
  { upto ord stop with good := fun n => (upto ord stop).good n && keep n }

/-- Before the timers: nothing touches the clock. -/
def early1 : Scan := guarded loadOrd 0x80F0 (writesIn noClock)

/-- Behind the timers: only Start and Select touch it. -/
def late3 : Scan := guarded loadOrd 0x8178 fun n => writesIn noClock n || (writesIn (· != 0x77F) n && puts 0x7A2 (.set [0,24]) n)

/-- What the title masks say of the timers. -/
def timerCells : Cells := (0x780, below 17) :: (span 0x781 0x21 ++ [0x7A3]).map (fun a => (a, if a == 0x789 then below 25 else .set [0])) ++ [(0x7A2, .set ((List.range 24).map fun i => (i+1).toUInt8)), (0x77F, .top)]

/-- The timers behind the loop. `$7A2` may be 0 as far as this goes. -/
def tickedCells : Cells := (0x780, below 17) :: (span 0x781 0x21 ++ [0x7A3]).map (fun a => (a, if a == 0x789 then below 25 else .set [0])) ++ [(0x7A2, below 25), (0x77F, .top)]

def timerBase : Node := between 0x80F0 regP (paint (Array.replicate 0x800 .top) ([(0x770, .set [0]), (0x776, .set [0,0x80]), (0x747, .set [0])] ++ timerCells))
def timerNode (cells : Cells) : Node := ⟨timerBase.reg, paint timerBase.g cells⟩

def ticking : Scan := guarded { pinch := fun _ => 0, memo := fun _ => false } 0x8119 (writesIn isTimer)

/-- The timer loop from `$7A2` = `v` and `$77F` in `p`. -/
def tickOk (v : UInt8) (p : VS) (post : Node → Bool) : Bool :=
  passes ticking 400 (timerNode [(0x7A2, .set [v]), (0x77F, p)]) fun m =>
    quiet m.node.g && m.node.reg.p.sub regP && tickedCells.all (fun c => (gAt m.node.g c.1).sub c.2) && m.node.reg.s == 0xFC && post m.node

def smallTick (v p : UInt8) : Bool := tickOk v (.set [p]) fun n =>
  if p == 0 then eqByte n.g 0x7A2 (v-1) && eqByte n.g 0x77F 20 else eqByte n.g 0x7A2 v && eqByte n.g 0x77F (p-1)
def largeTick (v : UInt8) : Bool := tickOk v (.set (allBytes.filter fun p => 21 ≤ p && p ≤ 128)) fun n =>
  eqByte n.g 0x7A2 v && (gAt n.g 0x77F).sub (.set (allBytes.filter fun p => 20 ≤ p && p ≤ 127))
def negTick (v : UInt8) : Bool := tickOk v (.set (allBytes.filter fun p => 129 ≤ p)) fun n => eqByte n.g 0x7A2 (v-1) && eqByte n.g 0x77F 20

/-- All cases: each value of `$77F` below 21, 21 to 128, and the negative rest. -/
def ticksOk : Bool := (List.range 24).all fun i => let v := (i+1).toUInt8
  (List.range 21).all (fun p => smallTick v p.toUInt8) && largeTick v && negTick v

/-- The masks at `$80F0` and at `$8119` between the pieces. -/
def reachesTimers (n : Node) : Bool := decide (n.g.size = 0x800) && n.sub timerBase
def ticked (n : Node) : Node := between 0x8119 regP (paint n.g (tickedCells ++ [(0x7A2, .set ((List.range 24).map fun i => (i+1).toUInt8))]))

/-- One handler run from a title mask. It ends in one of `news`, a new game, or in a title mask. -/
def clockEnd (rows news : List Node) (m : Mark) : Bool :=
  let e := entry m.node.g
  back m && !m.seen && decide (m.node.g.size = 0x800) &&
    if eqByte e.g 0x770 0 then excludes e.g 0x7A2 0 && among rows e else among news e

/-- All states of `r` at the timers, as one mask. -/
def atTimers (r : Node) : Node := match (run early1 60000 (between 0x808F plainP r.g)).ends with
  | [] => r
  | a :: l => l.foldl (fun x m => combine x m.node) a.node

def clockOk (rows news : List Node) (r : Node) : Bool :=
  let j := atTimers r
  entryOk r && quiet r.g && reachesTimers j && passes early1 60000 (between 0x808F plainP r.g) (fun m => !m.seen && quiet m.node.g && m.node.sub j) &&
    passes late3 200000 (ticked j) (clockEnd rows news)

/-! ## The other masks -/

def overPick (n : Node) : Order := if eqByte n.g 0x772 0 then overOrd else overText

/-- The other player's turn, or a new game: the masks before the first one of the load. -/
def turnOk (rows : List Ranked) (r : Node) : Bool := entryOk r && sweeps (pays rows 0) (tuned (melody silent) overOrd) 60000 r
def newOk (rows : List Ranked) (r : Node) : Bool := sweeps (pays rows 0) (if eqByte r.g 0x772 0 then overOrd else steady) 60000 r

/-- A handler run from a mask of the game over ends in one of `rows`. -/
def overOk (rows : List Node) (r : Node) : Bool := entryOk r && sweeps (fun m => among rows (entry m.node.g)) (tuned (melody eventNo) (overPick r)) 60000 r

end Smb.Bound.Sweep

import Smb.Exec.Game.Sweep

/-!
# A streaming, cycle-aware reachability checker

Only memoized cutpoints occupy the cache. On a match, check *inclusion*
before closing the cycle. Drop the pre-state after each verified instruction.
The Boolean on a node means "a real area clearing call has already occurred
in this execution"; it is preserved by subsumption.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def Node.sub (a b : Node) : Bool :=
  a.reg.pc == b.reg.pc && a.reg.s == b.reg.s &&
  a.reg.a.sub b.reg.a && a.reg.x.sub b.reg.x && a.reg.y.sub b.reg.y && a.reg.p.sub b.reg.p &&
  (List.range b.g.size).all fun n => (gAt a.g n.toUInt16).sub (gAt b.g n.toUInt16)

structure Mark where
  seen : Bool
  node : Node
  deriving Inhabited

def Mark.sub (a b : Mark) := a.seen == b.seen && a.node.sub b.node

def Mark.now (a : Mark) :=
  a.seen || (a.node.reg.pc == 0x90CC && a.node.reg.y.sub (.set [0x4B]))

structure Work where
  todo : List Mark := []
  book : List Mark := []
  ends : List Mark := []
  deriving Inhabited

/-- A reusable, independently checked instruction. It only constrains the
RAM addresses in `before.cells`. All unrelated RAM can vary between uses.
The proof is erased by the evaluator, the check that constructs it is not. -/
structure Ticket (rom : Cart) where
  before : Box
  patch : Patch
  checked :
    ((loadBox rom #[] (spread patch.bs) before && loadOkBox rom #[] before) ||
     checkBox rom (protect patch.wr) #[] (spread patch.bs) before ||
     (ioBox rom #[] (spread patch.bs) before && ioOkBox rom before)) = true

def acceptsBox (s : Node) (b : Box) : Bool :=
  s.reg.pc == b.pc && s.reg.s == b.s &&
  s.reg.a.sub b.a && s.reg.x.sub b.x && s.reg.y.sub b.y && s.reg.p.sub b.p &&
  b.cells.all fun c => (gAt s.g c.1).sub c.2

def useTickets (rom : Cart) (s : Node) : List (Ticket rom) → Option (List Node)
  | [] => advance rom s
  | t :: rest =>
    if acceptsBox s t.before then some (t.patch.bs.map (s.post t.patch.wr))
    else useTickets rom s rest

structure Scan where
  rom : Cart
  stop : Node → Bool
  good : Node → Bool
  memo : UInt16 → Bool
  relax : Node → Node := id
  tickets : UInt16 → List (Ticket rom) := fun _ => []
  pinch : UInt16 → Nat := fun _ => 0

def Scan.next (cfg : Scan) (s : Node) :=
  useTickets cfg.rom s (cfg.tickets s.reg.pc)

def Scan.expand (cfg : Scan) (a : Mark) : Mark :=
  if cfg.memo a.node.reg.pc then
    let b := cfg.relax a.node
    if a.node.sub b then ⟨a.seen,b⟩ else a
  else a

def Work.push (cfg : Scan) (s : Mark) (w : Work) (ns : List Node) : Work :=
  { w with
    todo := (ns.map fun n => Mark.mk s.now n) ++ w.todo
    book := if cfg.memo s.node.reg.pc then s :: w.book else w.book }

def Work.tick (cfg : Scan) (w : Work) : Option Work := do
  let a :: todo := w.todo | none
  let s := cfg.expand a
  let rest := { w with todo }
  if w.book.any (s.sub ·) then return rest
  if cfg.stop s.node then return { rest with ends := s :: w.ends }
  if !cfg.good s.node then none else
  let ns ← cfg.next s.node
  return rest.push cfg s ns

def combine (a b : Node) : Node :=
  ⟨a.reg.join b.reg,Array.zipWith VS.join a.g b.g⟩

def joinMark (a b : Mark) : Mark := ⟨a.seen, combine a.node b.node⟩

def pinRank (cfg : Scan) (m : Mark) : Nat := cfg.pinch m.node.reg.pc

/-- Explore from one instruction boundary to the next merge point.
Coverage is checked independently of sorting, the chosen program points,
and the widening procedure. Do not merge slow and fast handler paths. -/
def queueGuess (cfg : Scan) (a : Mark) (l : List Mark) : List Mark :=
  let sorted := (a :: l).mergeSort fun u v => pinRank cfg u ≤ pinRank cfg v
  match sorted with
  | [] => []
  | b :: rest =>
    if pinRank cfg b == 0 then sorted else
    let (similar,other) := rest.partition fun m =>
      b.seen == m.seen && b.node.reg.pc == m.node.reg.pc && b.node.reg.s == m.node.reg.s
    similar.foldl joinMark b :: other

def Work.schedule (cfg : Scan) (w : Work) : Work :=
  match w.todo with
  | a :: b :: l =>
    if pinRank cfg a == 0 then w else
    let new := queueGuess cfg a (b :: l)
    if w.todo.all fun x => new.any (x.sub ·) then { w with todo := new } else w
  | _ => w

def Work.scan (cfg : Scan) : Nat → Work → Work
  | 0, w => w
  | n+1, w => match (w.schedule cfg).tick cfg with
    | none => w
    | some u => u.scan cfg n

def run (cfg : Scan) (fuel : Nat) (s : Node) : Work :=
  Work.scan cfg fuel { todo := [⟨false,s⟩] }

/-- No more runs may remain to be explored. A timeout or a rejected row
leaves at least one element in todo. -/
def passes (cfg : Scan) (fuel : Nat) (s : Node) (post : Mark → Bool) : Bool :=
  let w := run cfg fuel s
  w.todo.isEmpty && w.ends.all post

def standardMemo (pc : UInt16) : Bool :=
  [0x80EA,0x813D,0x8150,0x8245,0x82E6].contains pc

def regP : VS :=
  .set (allBytes.filter fun p => p &&& 0x34 == 0x24)

def standardRelax (s : Node) : Node :=
  let b := { s.reg with a := .top, p := regP }
  if s.reg.pc == 0x80EA then
    let wr := [0,0x6FC,0x6FD,0x74A,0x74B,0x1F8,0x1F9,0x1FA,0x1FB]
    ⟨{b with x := .top, y := .top}, paint s.g (forget wr)⟩
  else ⟨b,s.g⟩

abbrev Index (rom : Cart) := Array (List (Ticket rom))

def searchIndex {rom : Cart} (db : Index rom) (pc : UInt16) :=
  db.getD (pc &&& 0x7FFF).toNat []

/-- Learn by exploration, but make each entry prove its own hardware check.
Neither the training route nor the indexing has to be complete or correct.
Missed instructions fall back on an uncached, checked single step. -/
def train (cfg : Scan) (limit : Nat) (start : Node) : Index cfg.rom := Id.run do
  let mut db : Index cfg.rom := Array.replicate 0x8000 []
  let mut w : Work := {todo := [⟨false,start⟩]}
  for _ in [:limit] do
    let a :: _ := w.todo | break
    let some next := w.tick cfg | break
    let s := (cfg.expand a).node
    let i := (s.reg.pc &&& 0x7FFF).toNat
    let rows := db.getD i []
    if !cfg.stop s && !rows.any (fun t => acceptsBox s t.before) then
      let h := s.guess cfg.rom
      if ok : verify cfg.rom s h then
        let t : Ticket cfg.rom := ⟨s.view h.rd,h,ok⟩
        db := db.setIfInBounds i (t :: rows)
    w := next
  return db

def joyIndex (rom : Cart) : Index rom :=
  let start : Node := ⟨{pc := 0x80E7, s := 0xFC, a := .top, x := .top, y := .top, p := regP, cells := []}, Array.replicate 0x800 .top⟩
  let pinch : Node → Node := fun a =>
    ⟨{a.reg with a := .top, p := regP},paint a.g (forget [0,0x100 + a.reg.s.toUInt16])⟩
  let cfg : Scan := {rom, stop := fun a => a.reg.pc == 0x80EA, good := fun _ => true, memo := fun pc => pc == 0x8E77, relax := pinch}
  train cfg 1200 start

def eqByte (g : Global) (a : UInt16) (v : UInt8) := (gAt g a).sub (.set [v])
def excludes (g : Global) (a : UInt16) (v : UInt8) := !(gAt g a).mem v

/-- No early exit or pipe entry in the pre-control handlers. -/
def quiet (g : Global) : Bool :=
  excludes g 0x770 1 || (eqByte g 0x75F 0 && eqByte g 0x75C 0 &&
    (excludes g 0x772 3 || excludes g 0x0E 3))

private def absOp (op : UInt8) : Bool :=
  op == 0x0E || op == 0x2E || op == 0x4E || op == 0x6E || op == 0xCE || op == 0xEE
private def absXOp (op : UInt8) : Bool :=
  op == 0x1E || op == 0x3E || op == 0x5E || op == 0x7E || op == 0xDE || op == 0xFE
private def ctrlAddr (a : UInt16) : Bool := 0x2000 ≤ a && a < 0x4000 && a &&& 7 == 0

def readable (cart : Cart) (b : Box) : Bool :=
  0x8000 ≤ b.pc && b.pc ≤ 0xFFF0 &&
  !(absOp (cart b.pc) && ctrlAddr (base (cart (b.pc + 1)) (cart (b.pc + 2)))) &&
  (!(absXOp (cart b.pc)) || (List.range 256).all fun n =>
    !b.x.mem n.toUInt8 || !ctrlAddr (base (cart (b.pc + 1)) (cart (b.pc + 2)) + n.toUInt8.toUInt16))

def allows (cart : Cart) (s : Node) : Bool :=
  readable cart s.reg && s.reg.pc != 0x8057 && quiet s.g &&
  (s.reg.pc != 0x90CC || !s.reg.y.mem 0x4B || (s.reg.s == 0xF7 && s.reg.p.sub regP))

def tail (s : Node) : Bool := s.reg.pc == 0x8178

def back (m : Mark) : Bool :=
  m.node.reg.s == 0xFB && (gAt m.node.g 0x1FD).sub regP &&
  eqByte m.node.g 0x1FE 0x57 && eqByte m.node.g 0x1FF 0x80 && quiet m.node.g

/-- At the ROL of each controller bit we need neither previous bits nor
the just-popped stack byte. Y still records the exact iteration. -/
def keep (pc : UInt16) : Bool := pc == 0x8E77 || standardMemo pc

def coarsen (s : Node) : Node :=
  if s.reg.pc == 0x8E77 then
    ⟨{s.reg with a := .top, p := regP},paint s.g (forget [0,0x100 + s.reg.s.toUInt16])⟩
  else standardRelax s

/-- Merge only the handler's main straight-line checkpoints, never two
unrelated calls into a shared subroutine with different return contexts. -/
def pins (pc : UInt16) : Nat :=
  match pc with
  | 0x80C6 => 1
  | 0x80E4 => 2
  | 0x80E7 => 3
  | 0x80EA => 4
  | 0x80ED => 5
  | 0x80F0 => 6
  | 0x8138 => 7
  | 0x8175 => 8
  | _ => 0

end Smb.Bound.Sweep

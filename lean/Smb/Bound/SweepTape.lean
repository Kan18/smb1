import Smb.Bound.SweepOverOrder

/-!
# The demo of the title screen: the executable check

When the timer of the demo runs out, the menu plays scripted buttons in the ordinary game engine (mode 0, task 3). The demo
is swept handler run by handler run from its first frame to its last (`runTape`). That is cheap for three reasons.

* `$77F` is 20 in the first frame, whatever came before, and the buttons are scripted. What is left open is the frame
  counter `$09` and the phase `$6E0` of the sprite shuffle. Of `$09` only the value mod 4 matters, besides graphics. So
  there are 12 cases, and each stays one mask (two when the palette is sent).
* Behind each handler run the cells that only carry graphics are forgotten (`noise`).
* Most instructions of a frame were run before with the same operands. `learn` keeps these checked steps (`Ticket`).

Every run ends in the next masks of the demo or goes back to the title (`resets`): by Start, Select, the end of the script or
the death of the demo's Mario. There the upload is swept, and what is behind it fits `homeNode`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-! ## Learned steps -/

/-- Follow the run from `start` and keep each checked instruction as a ticket, the last `cap` for each address. -/
def learn (cap : Nat) (cfg : Scan) (fuel : Nat) (start : Node) (db0 : Index cfg.rom) : Index cfg.rom := Id.run do
  let mut db := db0
  let mut w : Work := {todo := [⟨false,start⟩]}
  for _ in [:fuel] do
    let w' := w.schedule cfg
    let a :: _ := w'.todo | break
    let some next := w'.tick cfg | break
    let s := (cfg.expand a).node
    let i := (s.reg.pc &&& 0x7FFF).toNat
    let rows := db.getD i []
    if !cfg.stop s && !rows.any (fun t => acceptsBox s t.before) then
      let h := s.guess cfg.rom
      if ok : verify cfg.rom s h then
        db := db.setIfInBounds i ((⟨s.view h.rd,h,ok⟩ :: rows).take cap)
    w := next
  return db

def withDb (o : Order) (db : Index cart) : Order := { o with extra := searchIndex db }
def emptyDb : Index cart := Array.replicate 0x8000 []

/-! ## The order -/

/-- Cells that carry only graphics from one frame of the demo to the next, or that are written before they are read. -/
def noise (g : Global) : Cells :=
  forget (span 0 8 ++ [0xEB, 0x6D4] ++ span 0x160 0x9C ++ span 0x204 0xFC) ++
  (if eqByte g 0x300 0 then forget (span 0x302 0x3E) else []) ++ (if eqByte g 0x340 0 then forget (span 0x342 0x22) else [])

/-- `$BA1A` is where the search for a cannon ends. It reads random bytes, and finds none in 1-1. -/
def tapeOrd : Order := { loadOrd with
  memo := fun pc => pc == 0x8178 || pc == 0xBA1A || loadOrd.memo pc
  relax := fun s =>
    if s.reg.pc == 0x8178 then ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP }, paint s.g (noise s.g)⟩
    else if s.reg.pc == 0xBA1A then ⟨{ s.reg with a := .top, y := .top, p := regP }, s.g⟩ else loadOrd.relax s }

def tapeKeys : Keys := [0x770,0x772,0x0E,0x300,0x340,0x6E0,0x7A2,0x717,0x718]

/-! ## Back to the title -/

/-- Cells that nothing writes after the clear at power-on. -/
def still : List UInt16 := [0x771,0x77B,0x77C,0x77D,0x77E,0x7A4,0x7A5,0x7A6,0x7AE,0x7AF,0x7D0,0x7D1,0x7D2,0x7D3,0x7D4,0x7D5,0x7D6,0x7FB,0x7FE]

/-- What the next handler run can still see of the past when the title begins again, or at power-on. `InitializeGame` clears
the rest up to `$76F`, except `$160` to `$1FF`, and the sound cells. -/
def homeCells : Cells :=
  [(0x1FD, .set [0xA5]), (0x1FE, .set [0x57]), (0x1FF, .set [0x80]), (0x74E, .set [1]),
   (0x770, .set [0]), (0x772, .set [0]), (0x773, .set [0]), (0x775, below 4), (0x776, .set [0,0x80]), (0x778, .set [0x10,0x11,0x14,0x15]),
   (0x779, .set [0x06,0x1E]), (0x77A, .set [0,1]), (0x7A3, .set [0]), (0x7FC, .set [0]), (0x7FD, .set [0]), (0x7FF, .set [0xA5])] ++ scoreDigits ++ still.map fun a => (a, .set [0])

/-- Behind the upload of the handler run that clears the game. -/
def homeNode : Node := between 0x80C6 regP (paint (Array.replicate 0x800 .top) homeCells)

/-- The next handler run gets behind the upload with a state of `homeNode`. -/
def resets (o : Order) (e : Node) : Bool :=
  entryOk e && quiet e.g && passes (upto o 0x80C6) 20000 (between 0x808F plainP e.g) fun m => quiet m.node.g && m.node.sub homeNode

/-! ## The demo -/

def ongoing (n : Node) : Bool := eqByte n.g 0x770 0 && eqByte n.g 0x772 3

/-- One frame from `rows`: the masks behind it, and whether every run ends in one of these or goes back to the title. -/
def tapeFrame (o : Order) (rows : List Node) : Bool × List Node :=
  let works := rows.map (run (ordered o) 60000)
  let next := reduce tapeKeys (((works.flatMap Work.ends).map fun m => entry m.node.g).filter ongoing)
  (works.all fun w => w.todo.isEmpty && w.ends.all back && w.ends.all fun m =>
    let e := entry m.node.g
    next.any (e.sub ·) || resets o e, next)

/-- At most `n` frames from `rows`: either the demo is over, or at last every mask is in `dst`. -/
def runTape (dst : List Node) : Nat → Index cart → List Node → Bool
  | 0, _, rows => rows.all fun r => dst.any (r.sub ·)
  | n+1, db, rows => rows.isEmpty ||
    let db := if n % 8 == 0 then learn 24 (ordered (withDb tapeOrd db)) 60000 (rows.headD default) db else db
    let o := withDb tapeOrd db
    let r := tapeFrame o rows
    r.1 && runTape dst n db r.2

end Smb.Bound.Sweep

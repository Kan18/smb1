import Smb.Level.Surface.LateMid
import Smb.Level.Surface.LateStep

/-!
# Mario's cells in the second half of the frame

The second half goes from `$AEF6`, where `GameEngine` begins, to the handler's end at `$8178`: the fireballs, the six enemies' turns, the drawing, and the
small routines behind them. `own` has the cells of his that it is to leave alone. What it does change of him, and where, is `opens`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def cellsFrom (a n : Nat) : List UInt16 := (List.range n).map fun i => (a + i).toUInt16

/-- **His cells**: what he does (`$0E`, `$1D`), his place and speed with all fractions, his box, size and status, the screen's edges, the freeze `$747`,
and his timers (of `$780` to `$79F` all but the enemies' `$78A` to `$78F` and `$796` to `$79B`, his walking animation's `$781`, and the game timer's `$787`). -/
def own : List UInt16 := [0x0A, 0x0B, 0x0E, 0x1D, 0x33, 0x45, 0x57, 0x6D, 0x86, 0x9F, 0xB5, 0xCE, 0x400, 0x416, 0x433, 0x450, 0x456, 0x490, 0x499] ++
  cellsFrom 0x4AC 4 ++ cellsFrom 0x700 11 ++ [0x70C, 0x70E, 0x70F, 0x710, 0x713, 0x714, 0x716, 0x719] ++ cellsFrom 0x71A 4 ++
  [0x722, 0x723, 0x747, 0x754, 0x756, 0x757, 0x770, 0x772, 0x775, 0x77F, 0x780] ++ cellsFrom 0x782 5 ++ [0x788, 0x789] ++ cellsFrom 0x790 6 ++ cellsFrom 0x79C 4

/-- **What the second half changes of him openly**: his place on the screen (`$3AD`, `$3B8`), his offscreen bits (`$3D0`), his colours (`$3C4`), the
animation (`$70B`, `$70D`, `$711`, `$781`, and `$755`, all written by the drawing or the fireballs), and the buttons put away for the next frame (`$0C`, `$0D`). -/
def opens : List UInt16 := [0x0C, 0x0D, 0x3AD, 0x3B8, 0x3C4, 0x3D0, 0x70B, 0x70D, 0x711, 0x755, 0x781]

/-- He holds the pole. -/
def gripC : Cells := [(0x0E, .set [4])]
/-- The misc objects of the slots 6 to 8, where the jumping coins are; the area says that `$2A` to `$2F` are 0. -/
def coinCells : List UInt16 := [0x30, 0x31, 0x32]

/-- The game timer's digits. -/
def timeCells : List UInt16 := [0x7F8, 0x7F9, 0x7FA]
/-- What the enemies and the fireballs leave alone: his cells, the game timer with its own timer `$787`, and the misc objects. -/
def keeps : List UInt16 := 0x787 :: timeCells ++ coinCells ++ own

/-! ## The four classes of the slots 0 and 1 -/

inductive Cls | off | flag | dead | live
  deriving DecidableEq
def Cls.cells (k : Foe) : Cls → Cells
  | .off => offC k | .flag => flagC k | .dead => deadC k | .live => liveC k
/-- What a fireball may make of it. -/
def Cls.hit : Cls → List Cls
  | .live => [.live, .dead]
  | q => [q]
def Cls.all : List Cls := [.off, .flag, .dead, .live]
theorem Cls.mem_all (q : Cls) : q ∈ Cls.all := by cases q <;> decide

/-- With nothing followed of the slots. -/
def lightR : String := tailHints ++ slide ++ "\n"
/-- A piece of the frame's body: from `pc` to `e`, with the facts `l` in front and `l'` behind, `m` kept. -/
def pieceOk (hints : String) (pc e : UInt16) (x x' : VS) (m : List UInt16) (l l' : Cells) : Bool :=
  late.tripOk hints (some (e, [{ extEntry e 0xF9 with x := x', cells := sorted l' }])) none { held := m } [] [{ extEntry pc 0xF9 with x := x, cells := sorted l }] []

theorem piece {hints : String} {pc e : UInt16} {x x' : VS} {m : List UInt16} {l l' : Cells} (hp : pieceOk hints pc e x x' m l l' = true) (pl : plain l' = true)
    {c : Plan.Core} (h : Here pc 0xF9 x c) (k : Has l c.p.ram) :
    Thru late.spec V c fun c' => Here e 0xF9 x' c' ∧ Has l' c'.p.ram ∧ (∀ a ∈ m, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
  (way hp h k).mono fun _ ⟨h, k, m, s⟩ => ⟨h, k.unsort pl, m, s⟩

/-- A stretch of slot `k`'s turn that keeps `keeps` and `kept`. -/
def stepOk (hints : String) (k : Foe) (pc e : UInt16) (s : UInt8) (kept : List UInt16) (pre : Cells) (posts : List Cells) : Bool :=
  late.familiesOk hints (.set [k.x]) pc e s (famOf (keeps ++ kept) [tailCase (turnC k) pre posts])

end Smb.Level.Surface

import Smb.Exec.Launch366
import Smb.Exec.PoleBase

/-!
# At the foot of the flagpole, with the routine's own speeds

`PoleBase` lets the friction change the speed by 2 in every frame; that is the case only while he faces away from the way he moves (`$33` ≠ `$45`), and with it
the block's right side lets him get to a low grab at pixels 3176 and 3177. Here the speeds are those of `stepL` itself, for every input. A state keeps `$57`,
`$33`, `$45` and the class of `$700` (`cells`); `$705` and `$703` are free. `rightOk`: the closed set from beside the block, on either side, has no state from which
he rises at `$A6` at pixel 3158, 3159, 3176 or 3177.
-/
namespace Smb.Exec.PoleRight
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase

/-- What the routine asks of `$700`: at least `$0B`, `$19`, `$1C`, `$21`. -/
def rep (a : UInt8) : UInt8 := if a < 0x0B then 0 else if a < 0x19 then 0x0B else if a < 0x1C then 0x19 else if a < 0x21 then 0x1C else 0x21
def cells (x : LX) : LX := { x with f := 0, xa := rep x.xa, rs := 0 }

/-- `$705` and `$703` matter only by a carry and by not being 0. -/
def fill (x : LX) : List LX := [{ x with f := 0, rs := 0 }, { x with f := 0, rs := 1 }, { x with f := 0xFF, rs := 0 }, { x with f := 0xFF, rs := 1 }]
def fineGround (x : LX) : List LX := (fill x).flatMap fun z => (groundAny z).map cells
def fineAir (x : LX) : List LX := (fill x).flatMap fun z => (airAny z).map cells

/-- Behind a frame `$45` follows the speed. -/
def signed (v md : UInt8) : Bool := v == 0 || md == (if v < 128 then 1 else 2)
def reps : List UInt8 := [0, 0x0B, 0x19, 0x1C, 0x21]
def dirNos : List UInt8 := [0, 1, 2, 3]
def keys : List LX := speeds.flatMap fun v => dirNos.flatMap fun face => (dirNos.filter (signed v)).flatMap fun md => reps.map fun a => ⟨v, 0, face, md, a, 0⟩

def keyNo (x : LX) : Nat :=
  ((((if x.v < 128 then x.v.toNat else x.v.toNat - 0xD8 + 41) * 4 + x.face.toNat) * 4 + x.md.toNat) * 5 +
    (if x.xa < 0x0B then 0 else if x.xa < 0x19 then 1 else if x.xa < 0x1C then 2 else if x.xa < 0x21 then 3 else 4))

/-- The routine's results, by `keyNo`. -/
abbrev Tab := Array (List LX)
def tabOf (f : LX → List LX) : Tab := keys.foldl (init := Array.replicate 6480 []) fun t k => t.set! (keyNo k) (f k).eraseDups
def tabs (_ : Unit) : Tab × Tab := (tabOf fineGround, tabOf fineAir)
def tableOk (t : Tab × Tab) : Bool := keys.all fun k => (fineGround k).all (t.1[keyNo k]!).contains && (fineAir k).all (t.2[keyNo k]!).contains

structure RS where
  q : Int
  x : LX
  mode : Mode
  deriving DecidableEq, Repr, Inhabited

/-- `PoleBase.loose`. -/
def loose (s : RS) : Bool :=
  match s.mode with
  | .floor | .falls => beside s.q
  | .f2 | .s2 => true
  | _ => s.q < 3150 * 16 || 3187 * 16 ≤ s.q

/-- `PoleBase.ways`. -/
def ways (t : Tab × Tab) (s : RS) : List (LX × Way) :=
  match s.mode with
  | .floor => (t.1[keyNo s.x]!).map (·, ⟨true, false, false, .floor⟩) ++ (t.2[keyNo s.x]!).map (·, ⟨true, true, true, if 25 ≤ s.x.xa then .f1 else .s1⟩)
  | .falls => (t.2[keyNo s.x]!).flatMap fun p => [(p, ⟨true, true, false, .falls⟩), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)]
  | .f1 => (t.2[keyNo s.x]!).map (·, ⟨false, true, true, .f2⟩)
  | .s1 => (t.2[keyNo s.x]!).map (·, ⟨true, true, true, .s2⟩)
  | _ => []

/-- `PoleBase.after`. -/
def after (s : RS) (w : LX × Way) (stop : Bool) : RS :=
  let q := s.q + sv w.1.v
  let o := base (q / 16) w.2.low w.2.feet w.2.up w.1.v (dir w.1.v (w.1.md == 1))
  ⟨q + 16 * o.1, stoppedL w.1 (if o.2 || stop then 0 else w.1.v), if w.2.up && !risesOn (q / 16) true then .falls else w.2.to⟩

def succ (t : Tab × Tab) (s : RS) : List RS :=
  { s with x := { s.x with v := 0 } } :: { s with x := stoppedL s.x 0 } :: { s with x := stoppedL s.x s.x.v } :: (ways t s).flatMap fun w => bools.map (after s w)

def modeNo : Mode → Nat | .floor => 0 | .falls => 1 | .f1 => 2 | .f2 => 3 | .s1 => 4 | .s2 => 5
def code (s : RS) : Nat := ((s.q - 3146 * 16).toNat * 6480 + keyNo s.x) * 6 + modeNo s.mode
def inSet (h : ByteArray) (s : RS) : Bool := 3146 * 16 ≤ s.q && s.q < 3191 * 16 && h.get! (code s) == 1

def seeds : List RS := places.flatMap fun q => keys.flatMap fun x => [⟨q, x, .floor⟩, ⟨q, x, .falls⟩]
def blank : Nat → ByteArray → ByteArray
  | 0, h => h
  | n + 1, h => blank n (h.push 0)

def visit (a : List RS × ByteArray) (t : RS) : List RS × ByteArray :=
  let (l, h) := a
  if loose t || inSet h t then (l, h) else (t :: l, h.set! (code t) 1)

def grow (t : Tab × Tab) : Nat → List RS → ByteArray → ByteArray
  | 0, _, h => h
  | n + 1, l, h =>
    if l.isEmpty then h else
    let (next, h) := l.foldl (init := ([], h)) fun a s => (succ t s).foldl visit a
    grow t n next h

def met (t : Tab × Tab) : ByteArray := grow t 500 seeds (seeds.foldl (fun h s => h.set! (code s) 1) (blank (720 * 6480 * 6) (ByteArray.emptyWithCapacity (720 * 6480 * 6))))

def inReach (px : Int) : Bool := px == 3158 || px == 3159 || px == 3176 || px == 3177
/-- One more movement would have him rise at `$A6` with the pole in reach. -/
def low (t : Tab × Tab) (s : RS) : Bool := s.mode == .f1 && (t.2[keyNo s.x]!).any fun p => inReach ((s.q + sv p.v) / 16)

def modes : List Mode := [.floor, .falls, .f1, .f2, .s1, .s2]
def spots : List Int := (List.range 720).map fun n : Nat => (3146 * 16 + n : Int)
def closed (t : Tab × Tab) (h : ByteArray) : Bool :=
  spots.all fun q => keys.all fun x => modes.all fun m =>
    let s : RS := ⟨q, x, m⟩
    !inSet h s || (!low t s && (succ t s).all fun z => loose z || inSet h z)

def rightOk : Bool :=
  let t := tabs ()
  let h := met t
  tableOk t && seeds.all (inSet h) && closed t h

end Smb.Exec.PoleRight

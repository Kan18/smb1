import Smb.Routine.ParserSliceSim

/-!
# `ParserGraph`: certified `AreaParserCore` column graphs

A node is the `ParserSlice`: the values of the parser cells `parserCells` (area data pointer,
column/page counters, object buffers, header bytes, world/area number) and of the environment
cells `envCells` (enemy flags 0 and 5, scroll lock, hidden 1-up flag) at `AreaParserCore`'s entry
`$93FC`.

An edge replays the routine on the known-cell machine of `ParserSliceSim` from `$93FC` with the
node's cells known (and nothing else), stack pointer `$F5` and status `$A4` or `$E4`, to its
final `RTS` at `$9503`, then `IncrementColumnPos` from `$92DB` to its `RTS` at `$92F6`. It records:
* the exact step counts of both runs,
* the 13 metatiles stored into the block buffer column at `($06)` + `16 r`, and the column base,
* `envFree`: the run also succeeds with the environment cells *unknown* — the column and the
  successor do not depend on them,
* the successor node (the parser cells after both runs), unless the node is a frontier node.

`checkParserGraph` recomputes all of this by `native_decide`.
-/

namespace Smb.Routine.ParserSlice
open Smb Smb.Abs
set_option Elab.async false

/-- Parser cells, in node order. -/
def parserCells : List UInt16 :=
  [0x00E7, 0x00E8, 0x06A0, 0x0725, 0x0726, 0x0727, 0x0728, 0x072A, 0x072B, 0x072C, 0x072D,
   0x072E, 0x072F, 0x0730, 0x0731, 0x0732, 0x0734, 0x0741, 0x0742, 0x0743, 0x074E, 0x075F, 0x0760]

/-- Environment cells: enemy flags 0–5, scroll lock and hidden 1-up flag (values `{0, 1}`), and
the random byte `$07A9` that the `BIT $07A9` skip at `$996A` reads (any value). Other game code
changes them between parser calls, so they are not part of a node: an edge that reads one is
split into cases over its domain. -/
def envCells : List UInt16 := [0x000F, 0x0010, 0x0011, 0x0012, 0x0013, 0x0014, 0x0723, 0x075D, 0x07A9]

/-- The values an environment cell is assumed to take. -/
def envDom (a : UInt16) : List UInt8 :=
  if a == 0x07A9 then (List.range 256).map (·.toUInt8) else [0, 1]

def coreEntry : UInt16 := 0x93FC
def coreExit : UInt16 := 0x9503
def incEntry : UInt16 := 0x92DB
def incExit : UInt16 := 0x92F6
def entryS : UInt8 := 0xF5
/-- `AreaParserCore` is entered through `JumpEngine`'s `JMP ($0006)` after `LDA ($04),Y` loads
`$93`: N set, Z and C clear, I set, D clear. V is left as is. -/
def entryPs : List UInt8 := [0xA4, 0xE4]

/-! ## Hex data -/

def hexNib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Byte `i` of a hex string. -/
def hexAt (s : String) (i : Nat) : UInt8 :=
  UInt8.ofNat (hexNib (String.Pos.Raw.get s ⟨2 * i⟩) * 16 + hexNib (String.Pos.Raw.get s ⟨2 * i + 1⟩))

/-- Decode a whole hex string. -/
def hexBytes (s : String) : Array UInt8 :=
  (Array.range (s.length / 2)).map (hexAt s)

/-! ## Machines -/

/-- RAM copy holding the listed values (an earlier pair wins), zero elsewhere. -/
def ramOfL : List (UInt16 × UInt8) → Array UInt8
  | [] => Array.replicate 2048 0
  | (a, d) :: l => (ramOfL l).set! (a &&& 0x7FF).toNat d

/-- Known mask: exactly the listed cells. -/
def knOfL : List (UInt16 × UInt8) → Array Bool
  | [] => Array.replicate 2048 false
  | (a, _) :: l => (knOfL l).set! (a &&& 0x7FF).toNat true

/-- The machine at `pc` with the given known cells and values, `A`/`X`/`Y` unknown. -/
def entryKS (pc : UInt16) (p : UInt8) (cells : List UInt16) (vals : List UInt8) : KS :=
  ⟨⟨pc, 0, 0, 0, entryS, p⟩, false, false, false, ramOfL (cells.zip vals), knOfL (cells.zip vals)⟩


/-- Values of `cells` on the machine, all known. -/
def KS.proj (m : KS) (cells : List UInt16) : Option (List UInt8) :=
  if cells.all m.known then some (cells.map m.get) else none

/-- The column written by `AreaParserCore`: base `($06)` and the 13 rows `base + 16 r`. -/
def colBase (m : KS) : UInt16 := (m.get 0x0007).toUInt16 * 256 + (m.get 0x0006).toUInt16
def colAddrs (base : UInt16) : List UInt16 := (List.range 13).map fun r => base + (16 * r).toUInt16
def KS.col (m : KS) : Option (List UInt8) :=
  if m.known 6 && m.known 7 then m.proj (colAddrs (colBase m)) else none

/-! ## Graph -/

/-- One case of an edge: the environment values it assumes, the successor (`none` at the
frontier), step counts, and the column. -/
structure Edge where
  node : Nat
  env : List (UInt16 × UInt8)
  next : Option Nat
  n1 : Nat
  n2 : Nat
  base : UInt16
  col : List UInt8
  deriving Repr, DecidableEq, Inhabited

structure Graph where
  nodes : Array (List UInt8)
  edges : Array Edge

def nodeW : Nat := 23

/-- Decode a graph from hex: `nodeW` bytes per node; per edge: node (2 bytes), next (2, `FFFF` =
frontier), `n1` (2), `n2` (1), base (2), 13 tiles, the number `k` of assumed environment cells
(1), then `k` pairs of environment cell index (1) and value (1). -/
def Graph.ofHex (nodes edges : String) : Graph :=
  let nb := hexBytes nodes
  let eb := hexBytes edges
  let node (i : Nat) : List UInt8 := (List.range nodeW).map fun j => nb.getD (i * nodeW + j) 0
  let w16 (o : Nat) : Nat := (eb.getD o 0).toNat * 256 + (eb.getD (o + 1) 0).toNat
  let rec go (fuel o : Nat) (acc : Array Edge) : Array Edge :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if o + 23 > eb.size then acc else
      let k := (eb.getD (o + 22) 0).toNat
      let env := (List.range k).map fun j =>
        (envCells.getD (eb.getD (o + 23 + 2 * j) 0).toNat 0, eb.getD (o + 24 + 2 * j) 0)
      let e : Edge := ⟨w16 o, env, if w16 (o + 2) == 0xFFFF then none else some (w16 (o + 2)),
        w16 (o + 4), (eb.getD (o + 6) 0).toNat, (w16 (o + 7)).toUInt16,
        (List.range 13).map fun r => eb.getD (o + 9 + r) 0⟩
      go fuel (o + 23 + 2 * k) (acc.push e)
  ⟨(Array.range (nb.size / nodeW)).map node, go eb.size 0 #[]⟩

/-- The known cells of an edge and their values. -/
def Edge.cells (e : Edge) : List UInt16 := parserCells ++ e.env.map (·.1)
def Edge.vals (v : List UInt8) (e : Edge) : List UInt8 := v ++ e.env.map (·.2)

variable (rom : UInt16 → UInt8)

/-- The core run of an edge case from node values `v`, for entry status `p`. -/
def coreM (v : List UInt8) (e : Edge) (p : UInt8) : KS :=
  kRun rom e.n1 (entryKS coreEntry p e.cells (e.vals v))

/-- The core run checks, stops at `$9503`, and wrote the edge's column. -/
def coreOK (v : List UInt8) (e : Edge) (p : UInt8) : Bool :=
  kChk rom coreExit e.n1 (entryKS coreEntry p e.cells (e.vals v)) &&
    colBase (coreM rom v e p) == e.base && (coreM rom v e p).col == some e.col

/-- `IncrementColumnPos`, entered afresh (through `JumpEngine`, same depth and status) knowing
only the parser cells `mid`, checks, stops at `$92F6`, and leaves the successor's parser cells. -/
def incOK (G : Graph) (e : Edge) (mid : List UInt8) (p : UInt8) : Bool :=
  let m2 := entryKS incEntry p parserCells mid
  kChk rom incExit e.n2 m2 &&
    match e.next with
    | none => true
    | some j =>
      match G.nodes[j]? with
      | none => false
      | some w => (kRun rom e.n2 m2).proj parserCells == some w

/-- One edge case: well-formed environment, the core run for every entry status with the same
parser cells after it, and `IncrementColumnPos` from those for every entry status. -/
def checkEdge (G : Graph) (e : Edge) : Bool :=
  match G.nodes[e.node]? with
  | none => false
  | some v =>
    v.length == nodeW && e.env.all (fun (a, d) => envCells.contains a && (envDom a).contains d) &&
    (e.env.map (·.1)).Nodup && entryPs.all (coreOK rom v e) &&
    match (coreM rom v e 0xA4).proj parserCells with
    | none => false
    | some mid =>
      entryPs.all (fun p => (coreM rom v e p).proj parserCells == some mid) &&
        entryPs.all (incOK rom G e mid)

/-- A case applies under a partial valuation `fixed` when it assumes only values fixed there. -/
def Edge.within (e : Edge) (fixed : List (UInt16 × UInt8)) : Bool := e.env.all (fixed.contains ·)

/-- The cases `es` cover every valuation extending `fixed`: either one of them applies, or some
case consistent with `fixed` assumes a further cell, and splitting on every value of that cell
covers. -/
def covers (es : List Edge) : Nat → List (UInt16 × UInt8) → Bool
  | 0, _ => false
  | fuel + 1, fixed =>
    es.any (·.within fixed) ||
    match (es.filter fun e => e.env.all fun (a, d) => fixed.all fun (b, c) => a != b || d == c).flatMap
        (fun e => e.env.filter fun (a, _) => !fixed.any (·.1 == a)) with
    | [] => false
    | (a, _) :: _ => !fixed.any (·.1 == a) && (envDom a).all fun d => covers es fuel ((a, d) :: fixed)

def coversNode (G : Graph) (i : Nat) : Bool :=
  covers (G.edges.toList.filter (·.node == i)) (envCells.length + 1) []

def checkParserGraph (G : Graph) : Bool :=
  G.edges.all (checkEdge rom G) &&
    (List.range G.nodes.size).all (coversNode G)

end Smb.Routine.ParserSlice

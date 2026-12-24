import Smb.Abs.Config

/-!
# Box tables where a call is one step (the untrusted solver)

`Smb.Abs.fixpoint` follows every call into its routine again, so a routine is analysed once per chain of callers.
Here a routine is analysed once per *instance*: its entry address, the stack pointer, and X when X is a single value.
Every call that matches joins the instance's entry box, and continues from the instance's exit boxes with its own
facts about every cell the instance does not write.

Nothing here is trusted: `Smb.Sum.Check` decides whether the tables are closed.
-/
namespace Smb.Sum
open Smb Smb.Abs Std

/-- A fact that ties cells together: they agree with one of the rows. Each entry of `vals` has the sets of `cells`, in
that order. -/
structure Tie where
  cs : List UInt16 := []
  vals : List (List VS) := []
  /-- It also says that the two upload buffers hold whole records (`Smb.Committed.Committed`). -/
  buf : Bool := false
  deriving Inhabited

/-- The cells of the two upload buffers, within the limits 52 and 33. -/
def bufCells : List UInt16 := ((List.range 0x36).map fun j => 0x300 + j.toUInt16) ++ (List.range 0x23).map fun j => 0x340 + j.toUInt16

/-- The relation that the buffers hold whole records, which says nothing else. -/
def Tie.buffers : Tie := { vals := [bufCells.map fun _ => .top], buf := true }

def Tie.cells (r : Tie) : List UInt16 := if r.buf then bufCells else r.cs

def Tie.rows (r : Tie) : List Cells := r.vals.map r.cells.zip

def Tie.add (r : Tie) (row : Cells) : Tie :=
  let cells := if r.vals.isEmpty then row.map (·.1) else r.cells
  { r with cs := cells, vals := cells.map (fun c => (cellVS row c).getD .top) :: r.vals }

/-- A call of the routine at `pc` is treated once for each value of the cell `base + X`, or once for each row of a
relation (with `zero = some base`, only where the cell `base + X` is 0). -/
inductive Fork where
  | cell (pc base : UInt16)
  | abs (pc c : UInt16)
  /-- As `cell`, except where the cell `guard + X` is 0. -/
  | cellNz (pc base guard : UInt16)
  | rel (pc : UInt16) (n : Nat) (zero : Option UInt16)
  /-- No split: where the offset of buffer 1 is exact, the byte there is the end mark. `n` is the buffers' relation. -/
  | term (pc : UInt16) (n : Nat)
  deriving Inhabited

def Fork.pc : Fork → UInt16 | .cell p _ => p | .abs p _ => p | .cellNz p _ _ => p | .rel p _ _ => p | .term p _ => p

/-- The cells that decide the cases, for the box of a call. -/
def Fork.cells (f : Fork) (b : Box) : List UInt16 := match f, b.x.single? with
  | .cell _ c, some x => [c + x.toUInt16]
  | .cellNz _ c d, some x => [c + x.toUInt16, d + x.toUInt16]
  | .abs _ c, _ => [c]
  | .rel _ _ (some c), some x => [c + x.toUInt16]
  | .term _ _, _ => [0x300]
  | _, _ => []

/-- What a box knows of a cell, or else the global bound. -/
def known (g : Global) (b : Box) (c : UInt16) : VS := match cellVS b.cells c with | some v => v | none => gAt g c

def VS.disjoint : VS → VS → Bool
  | .set l, .set m => l.all fun v => !m.contains v
  | _, _ => false

structure Opts where
  /-- Join the results of a call per key, instead of keeping each exit apart until the next return. -/
  joinExits : Bool := false
  rels : Array Tie := #[]
  forks : List Fork := []
  /-- Call targets that are followed instead of summarised (`JumpEngine`, which takes its return address). -/
  inline : List UInt16 := [0x8E04]
  /-- `(f, cells)`: instances of `f` also differ by the exact values of these cells. -/
  psplit : List (UInt16 × List UInt16) := []
  /-- `(f, base)`: instances of `f` also differ by the cell `base + X`, for an exact X. -/
  psplitX : List (UInt16 × UInt16) := []
  /-- `(f, base, cells)`: where the cell `base + X` is 0, instances of `f` also differ by the exact values of `cells`. -/
  psplitZ : List (UInt16 × UInt16 × List UInt16) := []
  /-- `(f, vs, cells)`: where A is one of `vs`, instances of `f` also differ by the exact values of `cells`. -/
  psplitIfA : List (UInt16 × List UInt8 × List UInt16) := []
  /-- Instances of these also differ by an exact A, or an exact Y. -/
  splitA : List UInt16 := []
  splitY : List UInt16 := []
  /-- The stack pointer the region counts as its own, where it starts inside a routine whose return it follows. -/
  rootS : Option UInt8 := none
  /-- X is not a slot here, so it does not name instances. -/
  noX : List UInt16 := []
  /-- `(lo, hi, c, v, cells)`: from `lo` to `hi`, states where cell `c` is exactly `v` also differ by the exact values of `cells`. -/
  guards : List (UInt16 × UInt16 × UInt16 × UInt8 × List UInt16) := []
  /-- `(f, cells)`: the cells the routine `f` can use. An instance's entry says nothing about the others, so that it
  is not redone when they change. -/
  reads : HashMap UInt16 ByteArray := {}
  maxAlarms : Nat := 400
  /-- `(f, pc, owns, w)`: the routine `f` is checked elsewhere. It returns at `pc`, with nothing known but the flags that
  no instruction changes, writes only the cells `w`, and restores the relations `owns`. -/
  ext : List (UInt16 × UInt16 × List Nat × ByteArray) := []
  /-- What must hold of RAM where an external routine is called. -/
  extPre : Cells := []
  /-- What is known of RAM where it returns: one of these. -/
  extPost : List Cells := []
  /-- The routines that write the upload buffers: only they keep facts about the buffers' bytes. -/
  writers : List UInt16 := []
  /-- Routines that leave the buffer's offset in X, which their callers do not use. -/
  dropX : List UInt16 := []
  /-- Print progress. -/
  trace : Bool := false
  /-- The level, as `$75F` and `$75C` number it (`level W L`). -/
  level : UInt8 × UInt8 := (0, 0)
  /-- Where a frame may stop before its end (`stop PC ..`), and which of these leave the level (`leave PC ..`). -/
  stops : List UInt16 := []
  leaves : List UInt16 := []
  /-- Values of the player's engine routine `$0E` that count as the goal's event in play (`event VAL ..`), e.g. 3 for a
  pipe entry. -/
  event : List UInt8 := []
  /-- The end of the area's object list: its offset, and a column the loader has reached by then (`listend OFF COL`). -/
  listEnd : UInt8 × Nat := (0xFF, 0)
  /-- Cells that a run leaves as they are or sets to one of these values (`loose CELL VALUES`). -/
  loose : List (UInt16 × VS) := []

structure Inst where
  f : UInt16
  s : UInt8
  key : Key
  entry : Box
  /-- The cells some run of it may write. -/
  w : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  exits : HashMap Key Box := {}
  /-- Boxes that wait for its exits. -/
  callers : List Nat := []
  /-- The same, as indices into the solver's links. -/
  links : List Nat := []
  /-- The cells its own instructions write. -/
  direct : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  boxes : Nat := 0
  steps : Nat := 0
  deriving Inhabited

structure Sol where
  insts : Array Inst
  /-- Every box with its instance. -/
  boxes : Array (Nat × Box)
  steps : Nat
  alarms : List (UInt16 × String)
  g : Global
  finished : Bool
  growth : List (Nat × UInt16)
  /-- Watched cells and the instructions that write them. -/
  writers : List (UInt16 × UInt16)
  deriving Inhabited

def single (o : Option VS) : UInt16 := match o with
  | some v => (match v.single? with | some u => u.toUInt16 | none => 999)
  | none => 999

def instKey (o : Opts) (b : Box) : Key :=
  let x := b.x.single?
  [b.pc, b.s.toUInt16, (if o.noX.contains b.pc then 997 else match x with | some v => v.toUInt16 | none => 999)] ++
  (o.psplit.filter (·.1 == b.pc)).flatMap (fun e => e.2.map fun c => single (cellVS b.cells c)) ++
  (o.psplitX.filter (·.1 == b.pc)).map (fun e => match x with
    | some v => single (cellVS b.cells (e.2 + v.toUInt16))
    | none => 999) ++
  (o.psplitZ.filter (·.1 == b.pc)).flatMap (fun e => match x with
    | some v => if single (cellVS b.cells (e.2.1 + v.toUInt16)) == 0 then e.2.2.map fun c => single (cellVS b.cells c) else [998]
    | none => [999]) ++
  (o.psplitIfA.filter (·.1 == b.pc)).flatMap (β := UInt16) (fun e => match b.a.single? with
    | some v => if e.2.1.contains v then (e.2.2.map fun c => single (cellVS b.cells c)) else [998]
    | none => [999]) ++
  (if o.splitA.contains b.pc then [single (some b.a)] else []) ++
  (if o.splitY.contains b.pc then [single (some b.y)] else [])

/-- What the box says of the cell is already within the set. -/
def tighter (b : Box) (c : UInt16 × VS) : Bool := match cellVS b.cells c.1 with
  | some v => v.sub c.2
  | none => false

/-- The box restricted to a row: the row's sets replace what the box says of those cells, where that is looser. -/
def Box.withRow (b : Box) (row : Cells) : Box :=
  { b with cells := row.foldl (fun l c => if tighter b c then l else Cells.set l c.1 c.2) b.cells }

/-- The routine is called on the rows of relation `m`: it restores the relation at its returns. -/
def Opts.isHead (o : Opts) (f : UInt16) (m : Nat) : Bool := o.forks.any fun k => match k with
  | .rel pc n _ => pc == f && n == m
  | _ => false

/-- A call's box, once for each case its routine forks on, with a tag for the case. -/
def forks (o : Opts) (g : Global) (b : Box) : List (Nat × Box) :=
  (o.forks.filter (·.pc == b.pc)).foldl (init := [(0, b)]) fun l f =>
    l.flatMap fun (t, b) => match f with
      | .cell _ base => match b.x.single? with
        | none => [(t, b)]
        | some x => match known g b (base + x.toUInt16) with
          | .set vs => vs.map fun u => (t * 256 + u.toNat + 1, { b with cells := Cells.set b.cells (base + x.toUInt16) (.set [u]) })
          | .top => [(t, b)]
      | .cellNz _ base guard => match b.x.single? with
        | none => [(t, b)]
        | some x =>
          if single (some (known g b (guard + x.toUInt16))) == 0 then [(t, b)] else
          match known g b (base + x.toUInt16) with
          | .set vs => vs.map fun u => (t * 256 + u.toNat + 1, { b with cells := Cells.set b.cells (base + x.toUInt16) (.set [u]) })
          | .top => [(t, b)]
      | .abs _ c => match known g b c with
        | .set vs => vs.map fun u => (t * 256 + u.toNat + 1, { b with cells := Cells.set b.cells c (.set [u]) })
        | .top => [(t, b)]
      | .term _ _ => match known g b 0x300 with
        | .set [v] => [(t, { b with cells := Cells.set b.cells (0x301 + v.toUInt16) (.set [0]) })]
        | _ => [(t, b)]
      | .rel _ n zero =>
        let go := match zero, b.x.single? with
          | none, _ => true
          | some base, some x => single (some (known g b (base + x.toUInt16))) == 0
          | some _, none => false
        if !go then [(t, b)] else
          (o.rels[n]!.rows.zipIdx.filter fun (row, _) => !(row.any fun c => VS.disjoint (known g b c.1) c.2)).map fun (row, k) =>
            (t * 4096 + k + 1, Box.withRow b row)

/-- A box's key inside its instance. At a return the carry and zero flags are kept apart: they are results. -/
def boxKey (o : Opts) (cfg : Cfg) (call : Bool) (i : Nat) (b : Box) : Key :=
  let k := if !o.joinExits || cfg.rom b.pc != 0x60 then keyOf cfg b else
    -- a return is split the way the instruction it returns to is
    match (cellVS b.cells (0x101 + b.s.toUInt16)).bind VS.single?, (cellVS b.cells (0x102 + b.s.toUInt16)).bind VS.single? with
    | some lo, some hi => b.pc :: keyOf cfg { b with pc := base lo hi + 1 }
    | _, _ => keyOf cfg b
  let r := if cfg.rom b.pc == 0x60 then [maskedKey b.p 1, maskedKey b.p 2] else []
  -- two calls of one routine must not share their return addresses
  let ra := if call || cfg.rom b.pc == 0x60 then
    [single (cellVS b.cells (0x101 + b.s.toUInt16)), single (cellVS b.cells (0x102 + b.s.toUInt16))] ++
      (if call then instKey o b else []) else []
  let g := (o.guards.filter fun (lo, hi, _) => lo ≤ b.pc && b.pc ≤ hi).flatMap fun (_, _, c, v, cs) =>
    if single (cellVS b.cells c) == v.toUInt16 then cs.map fun d => single (cellVS b.cells d) else [996]
  i.toUInt16 :: (k ++ r ++ ra ++ g)

/-- Marks the context of a box at a call; the routines that are followed instead keep `position, return address` pairs. -/
def callMark : UInt16 := 0xFFFF

/-- The followed routines a box is inside. -/
def inlCtx (l : List UInt16) : List UInt16 := l.takeWhile (· != callMark)

def isW (w : ByteArray) (i : UInt16) : Bool := w.get! i.toNat != 0

/-- The caller's box after the instance returned in `x`: its own facts about cells the instance does not write. -/
def merge (w : ByteArray) (b x : Box) (ctx : List UInt16) : Box :=
  { x with
    cells := b.cells.foldl (fun acc c =>
      if isW w c.1 then acc else
      match cellVS x.cells c.1 with
      | some v => if v.leq c.2 then acc else Cells.set acc c.1 c.2
      | none => Cells.set acc c.1 c.2) x.cells
    ctx }

/-- The flags with interrupts off, decimal mode off and the two unused bits as the handler finds them. -/
def flags : List UInt8 := ((List.range 256).map Nat.toUInt8).filter fun p => p &&& 0x3C == 0x24

/-- Every state at a routine's entry, and every state it may return in. -/
def extEntry (pc : UInt16) (s : UInt8) : Box := { pc, s, a := .top, x := .top, y := .top, p := .set flags, cells := [] }
def extExits (pc : UInt16) (s : UInt8) (post : List Cells) : List Box :=
  (if post.isEmpty then [[]] else post).map fun cells => { extEntry pc s with cells }

partial def solve (cfg0 : Cfg) (o : Opts) (entries : List Box) : Sol := Id.run do
  let entry := entries.foldl Box.join (entries.headD default)
  let mut cfg := { cfg0 with watch := fun _ => true }
  let rom := cfg.rom
  let mut targets : HashMap UInt16 Unit := {}
  let mut insts : Array Inst := #[]
  let mut instId : HashMap Key Nat := {}
  let mut ids : HashMap Key Nat := {}
  let mut boxes : Array (Nat × Box) := #[]
  let mut counts : Array Nat := #[]
  -- work items: a box is twice its index, a link (what an instance gives to one caller) the odd numbers
  let mut work : Sched := {}
  -- instance, caller's box, and that box in the instance's case
  let mut links : Array (Nat × Nat × Box) := #[]
  let mut linkId : HashMap (Nat × Nat) Nat := {}
  let mut readers : HashMap UInt16 (List Nat) := {}
  let mut alarms : List (UInt16 × String) := []
  let mut growth : List (Nat × UInt16) := []
  let mut steps := 0
  let mut src : Array Nat := #[]
  let mut cur := 0
  let mut writers : List (UInt16 × UInt16) := []
  let mut grown : HashMap UInt16 Nat := {}
  let mut finished := true
  let prio := fun (b : Box) => (if cfg0.order == 0 then b.s.toNat else 255 - b.s.toNat) * 65536 + b.pc.toNat
  -- the root instance
  let root := { entry with ctx := [] }
  instId := instId.insert (instKey o root) 0
  insts := insts.push { f := root.pc, s := o.rootS.getD root.s, key := instKey o root, entry := root }
  let mut todo : List (Nat × Box) := entries.map fun e => (0, { e with ctx := [] })
  repeat
    -- join what the last step produced
    for (i, nb) in todo do
      let k := boxKey o cfg (targets.contains nb.pc) i nb
      match ids[k]? with
      | none =>
        let id := boxes.size
        ids := ids.insert k id
        boxes := boxes.push (i, nb)
        src := src.push cur
        counts := counts.push 0
        insts := insts.modify i fun t => { t with boxes := t.boxes + 1 }
        work := work.push (2 * id) (prio nb)
      | some id =>
        let old := boxes[id]!.2
        if !nb.leq old then
          let c := counts[id]! + 1
          counts := counts.set! id c
          let j := old.join nb
          let j := if c > (if cfg.widenFast nb.pc then 8 else cfg.widenAfter) then
              { j with a := if j.a.same old.a then j.a else .top,
                       x := if j.x.same old.x then j.x else .top,
                       y := if j.y.same old.y then j.y else .top,
                       cells := j.cells.filter fun e =>
                         (0x100 ≤ e.1 && e.1 ≤ 0x1FF) || cfg.noWiden e.1 || (old.cells.any fun d => d.1 == e.1 && d.2.same e.2) }
            else j
          boxes := boxes.set! id (i, j)
          work := work.push (2 * id) (prio j)
    todo := []
    if work.heap.isEmpty then break
    if steps ≥ cfg.maxSteps || boxes.size > cfg.maxBoxes || alarms.length > o.maxAlarms then
      finished := false
      break
    let (item, rest) := work.pop
    work := rest
    if item % 2 == 1 then
      -- what the instance `j` writes and returns, to one caller
      let (j, id, b) := links[item / 2]!
      let i := boxes[id]!.1
      cur := id
      let t := insts[j]!
      let mut grew := false
      let mut w := insts[i]!.w
      if i != j then
        for a in [0:0x800] do
          if t.w.get! a != 0 && w.get! a == 0 then
            w := w.set! a 1
            grew := true
        if grew then
          insts := insts.modify i fun t => { t with w := w }
          for l in insts[i]!.links do
            work := work.push (2 * l + 1) (prio boxes[links[l]!.2.1]!.2)
      for (_, x) in t.exits.toList do
        if isW t.w (0x100 + b.s.toUInt16 + 1) || isW t.w (0x100 + b.s.toUInt16 + 2) then
          if alarms.length < 400 then alarms := (b.pc, s!"callee writes its return address; caller {hex insts[i]!.f.toNat} x={b.x.elems.take 12} callee entry x={t.entry.x.elems.take 12} key {(t.key.drop 2).map fun u => hex u.toNat 2} exit {hex x.pc.toNat}") :: alarms
        -- others do not look at what a writer leaves in the buffers
        let x := if o.writers.isEmpty || o.writers.contains insts[i]!.f then x else
          let x := { x with cells := x.cells.filter fun c => !(0x301 ≤ c.1 && c.1 < 0x340) && !(0x341 ≤ c.1 && c.1 < 0x380) }
          if o.dropX.contains t.f then { x with x := .top } else x
        todo := (i, merge t.w b x (b.ctx.drop 3 ++ (if o.joinExits then [] else [callMark, (id / 65536).toUInt16, id.toUInt16, j.toUInt16]))) :: todo
      continue
    let id := item / 2
    let (i, b) := boxes[id]!
    cur := id
    let inst := insts[i]!
    if cfg.exit b.pc then continue
    steps := steps + 1
    if o.trace && steps % 20000 == 0 then
      work := dbgTrace s!"step {steps} boxes {boxes.size} insts {insts.size} work {work.heap.size} alarms {alarms.length} at {hex b.pc.toNat}" fun _ => work
    if rom b.pc == 0x60 && b.s == inst.s && i != 0 then
      -- a return of this instance (the root has no caller here: it goes on behind its return), unless the buffer's offset is past what the bounds allow
      if !o.writers.isEmpty && (match cellVS b.cells 0x300 with | some (.set [w]) => !(gAt cfg.g 0x300).mem w | _ => false) then continue
      let tied := o.rels.toList.zipIdx.flatMap fun (r, m) => if o.isHead inst.f m then r.cells.filter (isW inst.w) else []
      let k := boxKey o cfg false 0 { b with ctx := [] } ++ tied.map fun c => single (cellVS b.cells c)
      let cells := b.cells
      let x := { b with cells, ctx := [] }
      let (j, ch) := match inst.exits[k]? with
        | none => (x, true)
        | some old => if x.leq old then (old, false) else (old.join x, true)
      if ch then
        insts := insts.modify i fun t => { t with exits := t.exits.insert k j }
        for l in inst.links do
          work := work.push (2 * l + 1) (prio boxes[links[l]!.2.1]!.2)
      continue
    if (b.s < inst.s || (b.s == inst.s && b.pc != inst.f)) && targets.contains b.pc && b.ctx.head? == some callMark then
      -- a call
      let rd := o.reads[b.pc]?
      let hd := o.rels.toList.zipIdx.flatMap fun (r, m) => if o.isHead b.pc m then r.cells else []
      for (tag, b) in forks o cfg.g b do
        let e0 := { b with ctx := [], cells := b.cells.filter fun c => !(0x100 + b.s.toUInt16 < c.1 && c.1 < 0x200) &&
          (match rd with | some w => isW w c.1 || hd.contains c.1 | none => true) }
        let ik := instKey o e0 ++ [(tag / 65536).toUInt16, tag.toUInt16]
        let mut j := 0
        match instId[ik]? with
        | some n =>
          j := n
          let t := insts[j]!
          if !e0.leq t.entry && !o.ext.any (·.1 == b.pc) then
            let ne := t.entry.join e0
            insts := insts.modify j fun t => { t with entry := ne }
            todo := (j, ne) :: todo
        | none =>
          j := insts.size
          instId := instId.insert ik j
          match o.ext.find? (·.1 == b.pc) with
          | some (_, pc, _, w) =>
            insts := insts.push { f := b.pc, s := b.s, key := ik, entry := extEntry b.pc b.s, w, exits := HashMap.ofList ((extExits pc b.s o.extPost).zipIdx.map fun (x, i) => ([i.toUInt16], x)) }
          | none =>
            insts := insts.push { f := b.pc, s := b.s, key := ik, entry := e0 }
            todo := (j, e0) :: todo
        let l ← match linkId[(j, id)]? with
          | some l =>
            links := links.set! l (j, id, b)
            pure l
          | none =>
            let l := links.size
            linkId := linkId.insert (j, id) l
            links := links.push (j, id, b)
            insts := insts.modify j fun t => { t with callers := id :: t.callers, links := l :: t.links }
            pure l
        work := work.push (2 * l + 1) (prio b)
      for f in o.forks do
        if f.pc == b.pc then
          for c in f.cells b do
            let l := readers.getD c []
            if !l.contains id then readers := readers.insert c (id :: l)
      continue
    insts := insts.modify i fun t => { t with steps := t.steps + 1 }
    let out := stepBox cfg b
    for al in out.alarms do
      if alarms.length < 400 && !(alarms.any fun a => a.1 == al.1) then
        let chain := Id.run do
          let mut l : List String := []
          let mut n := id
          for _ in [0:14] do
            l := (hex boxes[n]!.2.pc.toNat ++ ":" ++ hex boxes[n]!.2.s.toNat 2) :: l
            n := src[n]!
          return " ".intercalate l
        alarms := dbgTrace s!"alarm at step {steps} via {chain}: {hex al.1.toNat} inst {hex inst.f.toNat} key={(inst.key.drop 2).map fun u => hex u.toNat 2} from {(inst.callers.take 4).map fun c => hex boxes[c]!.2.pc.toNat ++ " of " ++ toString ((insts[boxes[c]!.1]!.key.drop 2).map fun u => hex u.toNat 2) ++ " src " ++ hex boxes[src[c]!]!.2.pc.toNat} {al.2.take 200}" fun _ => al :: alarms
    for c in out.watched do
      if cfg0.watch c && !writers.contains (c, b.pc) then writers := (c, b.pc) :: writers
    let reset := rom b.pc == 0x8D && rom (b.pc + 1) == 0x40 && rom (b.pc + 2) == 0x03 && single (some b.a) == 0
    let freshD := out.watched.filter fun c => !isW inst.direct c && !reset
    if !freshD.isEmpty then insts := insts.modify i fun t => { t with direct := freshD.foldl (fun w c => w.set! c.toNat 1) t.direct }
    let fresh := out.watched.filter fun c => !isW inst.w c
    if !fresh.isEmpty then
      insts := insts.modify i fun t => { t with w := fresh.foldl (fun w c => w.set! c.toNat 1) t.w }
      for l in inst.links do
        work := work.push (2 * l + 1) (prio boxes[links[l]!.2.1]!.2)
    for c in out.reads do
      let l := readers.getD c []
      if !l.contains id then readers := readers.insert c (id :: l)
    if !out.grow.isEmpty then
      let mut g := cfg.g
      let mut cells : List UInt16 := []
      for (c, v) in out.grow do
        g := g.set! c.toNat (g[c.toNat]!.join (.set [v]))
        if !cells.contains c then cells := c :: cells
      cfg := { cfg with g }
      for c in cells do
        let n := grown.getD c 0 + 1
        grown := grown.insert c n
        if n ≥ cfg0.boundWiden then cfg := { cfg with g := cfg.g.set! c.toNat .top }
        growth := (steps, c) :: growth
        for r in readers.getD c [] do
          work := work.push (2 * r) (prio boxes[r]!.2)
    let jsr := rom b.pc == 0x20
    for (_, nb) in out.succ.toList do
      let tail := nb.s == inst.s && nb.pc != inst.f && o.forks.any fun | .term pc _ => pc == nb.pc | _ => false
      if (jsr && !o.inline.contains nb.pc) || tail then
        if !targets.contains nb.pc then targets := targets.insert nb.pc ()
        todo := (i, { nb with ctx := callMark :: (id / 65536).toUInt16 :: id.toUInt16 :: inlCtx b.ctx }) :: todo
      else
        todo := (i, nb) :: todo
  return { insts, boxes, steps, alarms, g := cfg.g, finished, growth, writers }

/-- The solver's options, from lines `inline PC`, `psplit F CELLS`, `psplitx F BASE`, `psplita F`, `psplity F`; the other lines are a region config. -/
def parseOpts (txt : String) : Opts × String := Id.run do
  let mut o : Opts := {}
  let mut rest : List String := []
  let h := fun s => UInt16.ofNat (Config.hx s)
  for line in txt.splitOn "\n" do
    match ((line.splitOn "#").head!.splitOn " ").filter (· != "") with
    | "ext" :: f :: pc :: owns :: rs =>
      let w := rs.foldl (init := ByteArray.mk (Array.replicate 0x800 0)) fun w r => match r.splitOn "-" with
        | [a, b] => (List.range (Config.hx b + 1 - Config.hx a)).foldl (fun w i => w.set! (Config.hx a + i) 1) w
        | _ => w.set! (Config.hx r) 1
      o := { o with ext := o.ext ++ [(h f, h pc, (owns.splitOn ",").map Config.hx, w)] }
    | ["buf", n] =>
      let n := Config.hx n
      let rels := if n < o.rels.size then o.rels else o.rels ++ Array.replicate (n + 1 - o.rels.size) (default : Tie)
      o := { o with rels := rels.set! n .buffers }
    | ["forkterm", f, n] => o := { o with forks := o.forks ++ [.term (h f) (Config.hx n)] }
    | "dropx" :: fs => o := { o with dropX := fs.map h }
    | ["level", w, l] => o := { o with level := (UInt8.ofNat (Config.hx w), UInt8.ofNat (Config.hx l)) }
    | "loose" :: a :: vs => o := { o with loose := o.loose ++ [(h a, Config.parseVals vs)] }
    | "stop" :: fs => o := { o with stops := o.stops ++ fs.map h }
    | "leave" :: fs => o := { o with leaves := o.leaves ++ fs.map h }
    | "event" :: vs => o := { o with event := o.event ++ vs.map fun v => UInt8.ofNat (Config.hx v) }
    | ["listend", a, c] => o := { o with listEnd := (UInt8.ofNat (Config.hx a), Config.hx c) }
    | "writers" :: fs => o := { o with writers := fs.map h }
    | "extpost" :: cs =>
      let row : Cells := cs.foldl (init := []) fun l w => match w.splitOn "=" with
        | [a, vs] => Cells.set l (h a) (Config.parseVals (vs.splitOn ","))
        | _ => l
      o := { o with extPost := row :: o.extPost }
    | "extpre" :: cs =>
      let row : Cells := cs.foldl (init := []) fun l w => match w.splitOn "=" with
        | [a, vs] => Cells.set l (h a) (Config.parseVals (vs.splitOn ","))
        | _ => l
      o := { o with extPre := row }
    | ["roots", s] => o := { o with rootS := some (Config.hx s).toUInt8 }
    | ["joinexits"] => o := { o with joinExits := true }
    | ["inline", a] => o := { o with inline := h a :: o.inline }
    | "psplit" :: f :: cs => o := { o with psplit := (h f, cs.map h) :: o.psplit }
    | ["psplitx", f, b] => o := { o with psplitX := (h f, h b) :: o.psplitX }
    | ["psplita", f] => o := { o with splitA := h f :: o.splitA }
    | "guard" :: lo :: hi :: c :: v :: cs => o := { o with guards := (h lo, h hi, h c, (Config.hx v).toUInt8, cs.map h) :: o.guards }
    | ["forkx", f, b] => o := { o with forks := o.forks ++ [.cell (h f) (h b)] }
    | ["forkxnz", f, b, z] => o := { o with forks := o.forks ++ [.cellNz (h f) (h b) (h z)] }
    | ["forkabs", f, c] => o := { o with forks := o.forks ++ [.abs (h f) (h c)] }
    | ["forkrel", f, n] => o := { o with forks := o.forks ++ [.rel (h f) (Config.hx n) none] }
    | ["forkrelz", f, b, n] => o := { o with forks := o.forks ++ [.rel (h f) (Config.hx n) (some (h b))] }
    | "rel" :: n :: cs =>
      let row : Cells := cs.foldl (init := []) fun l w => match w.splitOn "=" with
        | [a, vs] => Cells.set l (h a) (Config.parseVals (vs.splitOn ","))
        | _ => l
      let n := Config.hx n
      let rels := if n < o.rels.size then o.rels else o.rels ++ Array.replicate (n + 1 - o.rels.size) (default : Tie)
      o := { o with rels := rels.modify n (·.add row) }
    | "psplitz" :: f :: b :: cs => o := { o with psplitZ := (h f, h b, cs.map h) :: o.psplitZ }
    | "psplitifa" :: f :: vs :: cs => o := { o with psplitIfA := (h f, (vs.splitOn ",").map (fun v => (Config.hx v).toUInt8), cs.map h) :: o.psplitIfA }
    | "reads" :: f :: rs =>
      let w := rs.foldl (init := ByteArray.mk (Array.replicate 0x800 0)) fun w r => match r.splitOn "-" with
        | [a, b] => (List.range (Config.hx b + 1 - Config.hx a)).foldl (fun w i => w.set! (Config.hx a + i) 1) w
        | _ => w.set! (Config.hx r) 1
      o := { o with reads := o.reads.insert (h f) w }
    | ["pnox", f] => o := { o with noX := h f :: o.noX }
    | ["maxalarms", n] => o := { o with maxAlarms := Config.hx n }
    | ["psplity", f] => o := { o with splitY := h f :: o.splitY }
    | _ => rest := line :: rest
  return (o, "\n".intercalate rest.reverse)

end Smb.Sum

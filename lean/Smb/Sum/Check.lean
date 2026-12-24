import Smb.Sum.Solve

/-!
# Checking tables where a call is one step

A `Proc` is a piece of code entered in one of the boxes `entries`. Its table `T` holds the boxes of its own
instructions, the boxes at the first instruction of each routine it calls, and the boxes at the return instruction of
each. `w` marks the cells a run may write; `exits` are the boxes it ends in. A piece may also stop at one of the
addresses `A` (a change of mode, say), inside however many calls; `aborts` are its boxes there.

A box says what each cell may hold by itself. A `Tie` ties cells together: they agree with one of its rows. A piece
either *keeps* a relation (it holds at every step: no instruction of its own writes the cells), or *owns* it (it holds
at the entry and again at the exits), or says nothing about it.

`procOk` checks one piece against the pieces before it. `stepOk` is the check of one ordinary instruction; the proof
supplies `Smb.Mach.boxM` and its side conditions. `Smb.Level.Calls` proves this sound.
-/
namespace Smb.Sum
open Smb Smb.Abs Std

structure Proc where
  entries : List Box
  /-- The stack pointer at the entry: a box below it at a routine's first instruction is a call. -/
  s : UInt8
  w : ByteArray
  T : Table
  /-- It ends at these addresses, with stack pointer `sOut`. -/
  stops : List UInt16
  sOut : UInt8
  exits : List Box
  aborts : List Box := []
  keeps : List Nat := []
  owns : List Nat := []
  /-- Cells it leaves as they are or sets to one of the values given. No instruction does anything else to them. -/
  loose : List (UInt16 × VS) := []
  deriving Inhabited

/-- The cells a run leaves alone. -/
def Proc.prot (p : Proc) (a : UInt16) : Bool := a < 0x800 && p.w.get! a.toNat == 0

/-- What its own instructions must leave alone: also the cells of the relations it keeps. -/
def Proc.protOwn (p : Proc) (rels : Array Tie) : UInt16 → Bool :=
  let tied := p.keeps.flatMap fun n => rels[n]!.cells
  fun a => p.prot a || tied.contains a

/-- The cells of `loose`, besides. -/
def Proc.protStep (p : Proc) (rels : Array Tie) : UInt16 → Bool :=
  let own := p.protOwn rels
  let l := p.loose.map (·.1)
  fun a => own a || l.contains a

/-- What `q` does to the cells of `l` is allowed there: nothing, or a write of one of the values. -/
def Proc.gives (q : Proc) (l : List (UInt16 × VS)) : Bool :=
  l.all fun c => q.prot c.1 || q.loose.any fun d => d.1 == c.1 && d.2.sub c.2

def Proc.isExit (p : Proc) (pc : UInt16) (s : UInt8) : Bool := p.stops.contains pc && s == p.sOut

/-- The state is at the first instruction of a routine that this piece has called, or that it jumps to so that the
routine's return is its own (only routines marked 2 in `heads`). -/
def Proc.isCall (p : Proc) (heads : ByteArray) (pc : UInt16) (s : UInt8) : Bool :=
  let h := heads.get! (pc &&& 0x7FFF).toNat
  (p.entries.all fun e => e.pc != pc || e.s != s) && ((h != 0 && s < p.s) || (h == 2 && s == p.s))

/-- A box with cell `c` known to hold a value of `v`. -/
def pin (b : Box) (c : UInt16) (v : VS) : Box :=
  { b with cells := (c, v) :: b.cells.filter (·.1 != c) }

def pinRow (b : Box) (row : Cells) : Box := row.foldl (fun b c => if tighter b c then b else pin b c.1 c.2) b

/-- Whether a call's box splits into the rows of a relation. -/
def relGo (g : Global) (b : Box) : Option UInt16 → Bool
  | none => true
  | some base => match b.x with
    | .set [x] => (match known g b (base + x.toUInt16) with | .set [0] => true | _ => false)
    | _ => false

/-- One case split of a call's box. `keeps` are the relations that hold here. -/
def forkOne (rels : Array Tie) (keeps : List Nat) (g : Global) (f : Fork) (b : Box) : List Box :=
  match f with
  | .cell _ base => match b.x with
    | .set [x] => match known g b (base + x.toUInt16) with
      | .set l => l.map fun u => pin b (base + x.toUInt16) (.set [u])
      | .top => [b]
    | _ => [b]
  | .cellNz _ base guard => match b.x with
    | .set [x] => match known g b (guard + x.toUInt16), known g b (base + x.toUInt16) with
      | .set [0], _ => [b]
      | _, .set l => l.map fun u => pin b (base + x.toUInt16) (.set [u])
      | _, .top => [b]
    | _ => [b]
  | .abs _ c => match known g b c with
    | .set l => l.map fun u => pin b c (.set [u])
    | .top => [b]
  | .term _ n => if keeps.contains n && rels[n]!.buf then (match known g b 0x300 with
      | .set [v] => [pin b (0x301 + v.toUInt16) (.set [0])]
      | _ => [b])
    else [b]
  | .rel _ n zero =>
    if relGo g b zero && keeps.contains n then
      (rels[n]!.rows.filter fun row => !(row.any fun c => VS.disjoint (known g b c.1) c.2)).map (pinRow b)
    else [b]

def forkAll (rels : Array Tie) (keeps : List Nat) (F : List Fork) (g : Global) (b : Box) : List Box :=
  (F.filter (·.pc == b.pc)).foldl (init := [b]) fun l f => l.flatMap (forkOne rels keeps g f)

/-- `d` allows every state a call from `b` can return in through the exit `x`. -/
def afterCall (g : Global) (q : Proc) (b x d : Box) : Bool :=
  d.pc == x.pc && d.s == x.s && x.a.sub d.a && x.x.sub d.x && x.y.sub d.y && x.p.sub d.p &&
  d.cells.all fun c => cellCovered g x [] c || (q.prot c.1 && cellCovered g b [] c)

/-- No state within the bounds has the offset of buffer 1 that the box says. -/
def past (g : Global) (x : Box) : Bool := match known g x 0x300 with
  | .set [w] => !(gAt g 0x300).mem w
  | _ => false

/-- A call from `b` of the piece `q`: the entry fits, its writes are allowed, and every end is in the table. -/
def callOk (g : Global) (heads : ByteArray) (p q : Proc) (b : Box) : Bool :=
  q.entries.any (Box.le g b) &&
  (q.exits.all fun x => past g x || (p.T.at x.pc).any fun d => afterCall g q b x d && !p.isCall heads d.pc d.s) &&
  q.aborts.all fun x => p.aborts.any fun d => afterCall g q b x d

/-- The length of a record with control byte `c`. The same as `Smb.Committed.recSize`. -/
def recLen (c : UInt8) : Nat := 3 + (if c &&& 0x40 ≠ 0 then 1 else (c &&& 0x3F).toNat)

/-- The records in a buffer at `b`, from offset `i`, as far as the box knows them: where they end. -/
def chainB (g : Global) (x : Box) (b : UInt16) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i => match known g x (b + i.toUInt16) with
    | .top => none
    | .set l => if l == [0] then some i else if l.contains 0 then none else
      match known g x (b + i.toUInt16 + 2) with
      | .set (c :: cs) => if (c :: cs).all fun d => d &&& 0x3F != 0 && recLen d == recLen c then
          chainB g x b fuel (i + recLen c) else none
      | _ => none

/-- `q` leaves the `len` bytes from a buffer's offset cell `o` alone, or writes whole records from the offset on, ends
them with a zero within `lim`, and moves the offset there. `two`: buffer 2, whose offset may also stay 0. -/
def bufPart (g : Global) (q : Proc) (e x : Box) (o : UInt16) (len lim : Nat) (two : Bool) : Bool :=
  (List.range len).all (fun j => q.prot (o + j.toUInt16)) ||
  match known g e o, known g x o with
  | .set [v], .set [w] => !(gAt g o).mem w ||
    ((List.range v.toNat).all fun j => q.prot (o + 1 + j.toUInt16)) && match chainB g x (o + 1) (lim + 1) v.toNat with
      | some m => decide (m ≤ lim) && (w.toNat == m || (two && v == 0 && w == 0))
      | none => false
  | _, _ => false

/-- The box knows a buffer anew: whole records from its start, a zero within `lim`, and the offset there. This is how a
routine that writes a fixed text leaves buffer 1, whatever was in it. -/
def bufFresh (g : Global) (x : Box) (o : UInt16) (lim : Nat) : Bool :=
  match known g x o with
  | .set [w] => (match chainB g x (o + 1) (lim + 1) 0 with
    | some m => decide (m ≤ lim) && w.toNat == m
    | none => false)
  | _ => false

/-- Wherever `q` ends, the buffers hold whole records if they did before. -/
def bufOk (g : Global) (q : Proc) : Bool := q.entries.all fun e => (q.exits ++ q.aborts).all fun x => past g x ||
  (bufPart g q e x 0x300 0x36 52 false || bufFresh g x 0x300 52) &&
  (bufPart g q e x 0x340 0x23 33 true || bufFresh g x 0x340 33)

/-- The relation survives the writes of `q` to its cells: where `q` ends, such a cell holds a value that every row
allows, or the value it had. -/
def mild (g : Global) (r : Tie) (q : Proc) : Bool :=
  (!r.buf || bufOk g q) && r.cells.all fun c => q.prot c || (q.exits ++ q.aborts).all fun x =>
    (r.rows.all fun row => row.all fun d => d.1 != c || (known g x c).sub d.2) ||
    match known g x c with
    | .set [u] => q.entries.all fun e => match known g e c with | .set [v] => u == v | _ => false
    | _ => false

/-- Some row of the relation holds in every state of the box. -/
def rowIn (g : Global) (r : Tie) (b : Box) : Bool :=
  !r.buf && r.rows.any fun row => row.all fun c => (known g b c.1).sub c.2

/-- The relations of the callee hold at the call, and the caller's still hold after it. If the callee may stop on the
way, a relation the caller owns must hold at the call, in the box `b`, and the callee must leave its cells alone. -/
def relsOk (rels : Array Tie) (g : Global) (p q : Proc) (b : Box) : Bool :=
  (q.keeps ++ q.owns).all p.keeps.contains && q.gives p.loose &&
  (q.aborts.isEmpty || p.owns.all fun n => rowIn g rels[n]! b && rels[n]!.cells.all q.prot) &&
  p.keeps.all fun n => q.keeps.contains n || rels[n]!.cells.all q.prot || q.owns.contains n ||
    mild g rels[n]! q

def within (q p : Proc) : Bool := (List.range 0x800).all fun a => q.w.get! a == 0 || p.w.get! a != 0

def isZero : VS → Bool
  | .set [u] => u == 0
  | _ => false

def isTop : VS → Bool
  | .top => true
  | _ => false

/-- What the box `d` knows of the cell `a` is enough for every relation kept: each row allows its values, or it is 0 at
`$0340` and the relation is the buffers'. If the cell is a loose one, the values are among those given for it. -/
def fine (rels : Array Tie) (g : Global) (p : Proc) (a : UInt16) (d : Box) : Bool :=
  (p.loose.all fun c => c.1 != a || (known g d a).sub c.2) && p.keeps.all fun n =>
  !rels[n]!.cells.contains a ||
  (rels[n]!.buf && a == 0x340 && isZero (known g d a) && rels[n]!.vals.all fun vs => vs.all isTop) ||
  (!rels[n]!.buf && rels[n]!.rows.all fun row => row.all fun e => e.1 != a || (known g d a).sub e.2)

/-- A piece may write the tied or loose cell `a` itself if every box it can go to knows a fine value. -/
def writeOk (stepOk : (UInt16 → Bool) → Table → Box → Bool) (rels : Array Tie) (g : Global) (p : Proc) (b : Box)
    (a : UInt16) : Bool :=
  !p.prot a && stepOk (fun i => i != a && p.protStep rels i) (p.T.map fun l => l.filter (fine rels g p a)) b

/-- The cells this is tried for: buffer 2's offset, the player's speed, and the loose cells. -/
def resetOk (stepOk : (UInt16 → Bool) → Table → Box → Bool) (rels : Array Tie) (g : Global) (p : Proc) (b : Box) : Bool :=
  (([0x340, 0x57] : List UInt16) ++ p.loose.map (·.1)).any (writeOk stepOk rels g p b)

/-- The check of one piece, the `i`th of `ps`, which may call earlier ones. -/
def procOk (stepOk : (UInt16 → Bool) → Table → Box → Bool) (rels : Array Tie) (A : List UInt16) (F : List Fork)
    (g : Global) (heads : ByteArray) (cand : Box → List Nat) (K : List UInt16) (ps : Array Proc) (i : Nat) : Bool :=
  let p := ps[i]!
  p.entries.all (entryIn g p.T) && K.all p.prot &&
  (List.range 0x8000).all fun n => (p.T.getD n []).all fun b =>
    if A.contains b.pc then p.aborts.any (Box.le g b) && p.owns.all fun n => rowIn g rels[n]! b
    else if p.isExit b.pc b.s then past g b || (p.exits.any (Box.le g b) && p.owns.all fun n => rowIn g rels[n]! b)
    else if p.isCall heads b.pc b.s then
      (forkAll rels p.keeps F g b).all fun b => (cand b).any fun j =>
        decide (j < i) && callOk g heads p ps[j]! b && within ps[j]! p && relsOk rels g p ps[j]! b
    else stepOk (p.protStep rels) p.T b || resetOk stepOk rels g p b

/-- A routine that is checked elsewhere, as a piece with no table: it keeps the relations `keeps`, owns `owns`, and
writes only `w`. -/
def extPiece (f pc : UInt16) (s : UInt8) (pre : Cells) (post : List Cells) (w : ByteArray) (keeps owns : List Nat) :
    Proc :=
  { entries := [{ extEntry f s with cells := pre }], s, w, T := #[], stops := [pc], sOut := s, exits := extExits pc s post, keeps, owns }

/-- The pieces an option list takes from elsewhere, entered with stack pointer `s`. -/
def Opts.extPieces (o : Opts) (s : UInt16 → UInt8) : Array Proc := (o.ext.map fun (f, pc, owns, w) =>
  extPiece f pc (s f) o.extPre o.extPost w ((List.range o.rels.size).filter (!owns.contains ·)) owns).toArray

/-- The solver's instances as pieces, callees first. `stops` and `sOut` are the root's ends, `A` the addresses where
any piece may stop. `E` are the pieces checked elsewhere; they come first. -/
def build (r : Sol) (o : Opts) (rom : UInt16 → UInt8) (entries : List Box) (stops : List UInt16) (sOut : UInt8)
    (A : List UInt16) (E : Array Proc := #[]) : Array Proc := Id.run do
  let n := r.insts.size
  let mut bx : Array (List Box) := Array.replicate n []
  for (i, b) in r.boxes do
    bx := bx.modify i fun l => b :: l
  let mut calls : Array (List Nat) := Array.replicate n []
  let mut callBoxes : Array (List (Nat × Nat)) := Array.replicate n []
  for j in [0:n] do
    for c in r.insts[j]!.callers do
      let i := r.boxes[c]!.1
      calls := calls.modify i fun l => if l.contains j then l else j :: l
      callBoxes := callBoxes.modify i fun l => (c, j) :: l
  let mut order : Array Nat := #[]
  let mut state : Array Nat := Array.replicate n 0
  let mut stack : List (Nat × List Nat) := [(0, calls[0]!)]
  state := state.set! 0 1
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (i, []) :: t =>
      order := order.push i
      stack := t
    | (i, j :: l) :: t =>
      if state[j]! == 0 then
        state := state.set! j 1
        stack := (j, calls[j]!) :: (i, l) :: t
      else stack := (i, l) :: t
  let cellsOf := o.rels.map Tie.cells
  -- below an owner of a relation nothing is said about it, nor below a piece that writes its cells itself
  let mut below : Array (List Nat) := Array.replicate n []
  for i in order.reverse do
    let t := r.insts[i]!
    let here := (List.range o.rels.size).filter fun m =>
      below[i]!.contains m || (o.isHead t.f m && cellsOf[m]!.any (isW t.w)) || (i != 0 && cellsOf[m]!.any (isW t.direct))
    for j in calls[i]! do
      below := below.modify j fun l => here.foldl (fun l m => if l.contains m then l else m :: l) l
  let mut out : Array Proc := E
  let mut place : Array Nat := Array.replicate n 0
  for i in order do
    let t := r.insts[i]!
    if let some j := E.findIdx? fun q => q.entries.any fun e => e.pc == t.f && e.s == t.s then
      place := place.set! i j
      continue
    let top := bx[i]!.foldl (init := 0) fun n b => max n ((b.pc &&& 0x7FFF).toNat + 1)
    let T : Table := bx[i]!.foldl (init := Array.replicate top []) fun T b =>
      T.modify (b.pc &&& 0x7FFF).toNat fun l => { b with ctx := [] } :: l
    let callees := calls[i]!.map fun j => out[place[j]!]!
    let mut keeps : List Nat := []
    let mut owns : List Nat := []
    for m in [0:o.rels.size] do
      let cs := cellsOf[m]!
      if below[i]!.contains m || ((i != 0 || o.writers.contains t.f) && !o.isHead t.f m && cs.any (isW t.direct)) then continue
      if o.isHead t.f m && cs.any (isW t.w) then owns := m :: owns
      else
        let forked := bx[i]!.any fun b => b.s < t.s && o.isHead b.pc m
        if i == 0 || forked || cs.any (isW t.w) || callees.any fun q => q.keeps.contains m || q.owns.contains m then
          keeps := m :: keeps
    -- where it may stop: its own boxes, and its callees' with its own facts added
    let mut ab : HashMap Key Box := {}
    let akey := fun (b : Box) => [b.pc, b.s.toUInt16, single (some b.a), single (some b.y)] ++
      ((List.range (0xFF - b.s.toNat)).map fun d => single (cellVS b.cells (0x101 + b.s.toUInt16 + d.toUInt16)))
    let addA := fun (ab : HashMap Key Box) (b : Box) => match ab[akey b]? with
      | some c => ab.insert (akey b) (c.join b)
      | none => ab.insert (akey b) b
    for b in bx[i]! do
      if A.contains b.pc then ab := addA ab { b with ctx := [] }
    for (c, j) in callBoxes[i]! do
      let q := out[place[j]!]!
      if !q.aborts.isEmpty then
        let b := r.boxes[c]!.2
        for x in q.aborts do ab := addA ab (merge q.w b x [])
    let aborts := ab.toList.map (·.2)
    place := place.set! i out.size
    out := out.push <|
      if i == 0 then
        { entries, s := t.s, w := t.w, T, stops, sOut, aborts, keeps, owns, loose := o.loose
          exits := bx[0]!.filter (fun b => stops.contains b.pc && b.s == sOut) }
      else
        { entries := [t.entry], s := t.s, w := t.w, T, sOut := t.s, aborts, keeps, owns, loose := o.loose
          stops := (bx[i]!.filter fun b => rom b.pc == 0x60 && b.s == t.s).map (·.pc) |>.eraseDups
          exits := t.exits.toList.map (·.2) }
  return out

/-- The first instructions of the pieces. Those with a `.term` fork may also be jumped to. -/
def headsOf (F : List Fork) (ps : Array Proc) : ByteArray :=
  ps.foldl (init := ByteArray.mk (Array.replicate 0x8000 0)) fun h p =>
    p.entries.foldl (init := h) fun h e => h.set! (e.pc &&& 0x7FFF).toNat (if F.any (fun | .term pc _ => pc == e.pc | _ => false) then 2 else 1)

/-- The pieces entered at one address: the cells that are exact in all of their entries, and the pieces by those cells'
values. -/
structure Cand where
  cells : List UInt16 := []
  byKey : HashMap (List UInt16) (List Nat) := {}
  deriving Inhabited

def Cand.key (g : Global) (c : Cand) (b : Box) : List UInt16 := c.cells.map fun a => single (some (known g b a))

def candOf (g : Global) (ps : Array Proc) : Array Cand := Id.run do
  let mut at_ : Array (List Nat) := Array.replicate 0x8000 []
  for j in [0:ps.size] do
    match ps[ps.size - 1 - j]!.entries with
    | [] => pure ()
    | e :: _ => at_ := at_.modify (e.pc &&& 0x7FFF).toNat fun l => (ps.size - 1 - j) :: l
  at_.map fun l => Id.run do
    let exact := fun (j : Nat) (a : UInt16) => ps[j]!.entries.all fun e => single (some (known g e a)) < 256
    let mut c : Cand := {}
    match l with
    | [] => return c
    | j :: _ =>
      let some e := ps[j]!.entries.head? | return c
      if l.length > 8 then c := { c with cells := ((e.cells.map (·.1)).filter fun a => l.all fun j => exact j a) }
    for j in l.reverse do
      for e in ps[j]!.entries do
        c := { c with byKey := c.byKey.alter (c.key g e) fun o => some (j :: o.getD []) }
    return c

/-- The pieces a call's box may belong to. Only a hint: a wrong list makes the check fail. -/
def candAt (g : Global) (c : Array Cand) (b : Box) : List Nat :=
  let c := c.getD (b.pc &&& 0x7FFF).toNat {}
  c.byKey.getD (c.key g b) []

/-- `f` holds below `n`, worked out by several threads. -/
def parAll (n : Nat) (f : Nat → Bool) : Bool :=
  ((List.range 10).map fun t => Task.spawn fun _ => (List.range n).all fun i => i % 10 != t || f i).all Task.get

theorem parAll_sound {n : Nat} {f : Nat → Bool} (h : parAll n f = true) (i : Nat) (hi : i < n) : f i = true := by
  simp only [parAll, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply] at h
  have h' : ((List.range n).all fun j => j % 10 != i % 10 || f j) = true := h (i % 10) (Nat.mod_lt _ (by omega))
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h'
  exact (h' i hi).resolve_left (by simp)

/-- The check of every piece from the `k`th on; the pieces before are checked elsewhere. -/
def allOk (stepOk : (UInt16 → Bool) → Table → Box → Bool) (rels : Array Tie) (A : List UInt16) (F : List Fork)
    (g : Global) (K : List UInt16) (ps : Array Proc) (k : Nat := 0) : Bool :=
  let heads := headsOf F ps
  let c := candOf g ps
  let cand := candAt g c
  parAll ps.size fun i => decide (i < k) || procOk stepOk rels A F g heads cand K ps i

/-- `q` is a summary of the pieces `ps`: each case of `q`'s entries is one some piece takes, and that piece ends as `q`
may, writes no more than `q`, and leaves `q`'s relations in force. -/
def sums (rels : Array Tie) (F : List Fork) (g : Global) (ps : Array Proc) (q : Proc) : Bool :=
  let cand := candAt g (candOf g ps)
  q.entries.all fun e => (forkAll rels (q.keeps ++ q.owns) F g e).all fun b => (cand b).any fun j =>
    let p := ps[j]!
    decide (j < ps.size) && p.entries.any (Box.le g b) && p.exits.all (fun x => q.exits.any (Box.le g x)) &&
    p.aborts.isEmpty && within p q && p.gives q.loose && (p.keeps ++ p.owns).all (q.keeps ++ q.owns).contains &&
    (q.keeps ++ q.owns).all fun n => (p.keeps ++ p.owns).contains n || rels[n]!.cells.all p.prot

/-! ## What the level loader does to its position

It works through a pair of columns in eight tasks, one for each call. `$71F` counts them down from 8, and the column, page
`$725` and number `$726`, goes up at two of them. `$72C` is the offset in the list of the area's objects; the area says
where the list ends (`fin`) and a column the loader has reached by then (`col`). -/

def column (r : UInt16 → UInt8) : Nat := 16 * (r 0x725).toNat + (r 0x726).toNat

/-- One task, from `r` to `r'`. After the last object nothing is said. -/
def Ticked (fin : UInt8) (col : Nat) (r r' : UInt16 → UInt8) : Prop := r 0x72C ≠ fin →
  let t := (if r 0x71F = 0 then 8 else (r 0x71F).toNat) - 1
  t < 8 ∧ (r' 0x71F).toNat = t ∧ column r' = column r + (if t = 4 ∨ t = 0 then 1 else 0) ∧
    (r' 0x72C = fin → col ≤ column r')

def tickCells : List UInt16 := [0x71F, 0x725, 0x726, 0x72C]

instance (fin : UInt8) (col : Nat) (r r' : UInt16 → UInt8) : Decidable (Ticked fin col r r') := by unfold Ticked; infer_instance

/-- The value of a cell that the box knows exactly. -/
def exact (g : Global) (b : Box) (a : UInt16) : Bool := match known g b a with | .set [_] => true | _ => false
def exactly (g : Global) (b : Box) (a : UInt16) : UInt8 := match known g b a with | .set [u] => u | _ => 0

/-- Whether a call from the box `e` that returns in the box `x` does one task. -/
def tick (fin : UInt8) (col : Nat) (g : Global) (e x : Box) : Bool :=
  (exact g e 0x72C && exactly g e 0x72C == fin) ||
    (tickCells.all (exact g e) && tickCells.all (exact g x) && decide (Ticked fin col (exactly g e) (exactly g x)))

/-! ## Cuts

Instructions whose exact effect matters are left out of the region: it stops in front of them, they are proved
directly, and the region goes on behind them. A cut says what a box must know there, and which boxes cover the states
behind. -/

structure Cut where
  pc : UInt16
  pre : Box → Bool
  after : Box → List Box
  /-- The stack level the solver gives the part behind the cut. A cut inside a routine that may end by a jump into another
  one (a `forkterm` head) names that routine's own level, so that the jump counts as a call. Only a hint to the solver. -/
  root : UInt8 := 0xFF

def has (g : Global) (b : Box) (a : UInt16) (u : UInt8) : Bool := (known g b a).sub (.set [u])

/-- Instructions `$AFC8` to `$AFE2` add the scroll amount, 0 to 3, to the count `$73D` and to the screen's position, the
bytes `$71A` and `$71C`. It is in A and Y. -/
def scrollCut : Cut where
  pc := 0xAFC8
  pre b := b.p.sub (.set flags) && match b.a, b.y with
    | .set [u], .set [v] => u == v && decide (u ≤ 3)
    | _, _ => false
  after b := [{ b with
    pc := 0xAFE2, a := .top, p := .set flags,
    cells := b.cells.filter fun c => ![0x71A, 0x71C, 0x73F, 0x73D].contains c.1 }]

/-- `$AF6F` to the `rts` at `$AF92` runs one task of the level loader, the routine `q`, if a pair of columns is in work
or the screen has moved 32 pixels since the last pair. -/
def loadCut (g : Global) (q : Proc) : Cut where
  pc := 0xAF6F
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && (known g b 0x773).sub (.set [0, 6]) && has g b 0x340 0 &&
    b.cells.all fun c => decide (c.1 < 0x800)
  after b :=
    let b := { b with
      pc := 0xAF92, a := .top, x := .top, y := .top, p := .set flags, 
      cells := b.cells.filter fun c => ![0x73D, 0x1F8, 0x1F9].contains c.1 }
    b :: q.exits.map fun x => { merge q.w b x [] with pc := 0xAF92, s := 0xF9 }

/-! ## Modes: what a part of a frame may do to the cells that are followed -/

/-- How closely a part of a frame is followed: the cells it must leave alone, and those it must leave alone or set to one
of the values given. What else happens to them happens at the cuts. -/
structure Follow where
  held : List UInt16
  loose : List (UInt16 × VS) := []
  /-- The part can reach no cut but the next one. -/
  solo : Bool := false

def Follow.cells (m : Follow) : List UInt16 := m.held ++ m.loose.map (·.1)

/-- The screen's position, the count of pixels since the level loader last ran, and where the loader is. -/
def loading : Follow := { held := [0x71A, 0x71C, 0x73D, 0x71F, 0x725, 0x726, 0x72C] }

/-! ## Frames in which Mario is in normal control

`$0E` is 8. His routine is entered at `$B0E9`; from there to the background collision at `$B15A` the old theorem
`Thru.move` gives every cell of the game, so that stretch is one cut. Behind it only the collision's push out of a wall
moves him. -/

/-- What the stretch from `$B0E9` to `$B15A` writes. -/
def moveRanges : List (UInt16 × UInt16) := [(0, 2), (4, 7), (0xA, 0xC), (0x1D, 0x1D), (0x33, 0x33), (0x45, 0x45), (0x57, 0x57),
  (0x6D, 0x6D), (0x86, 0x86), (0x9F, 0x9F), (0xB5, 0xB5), (0xCE, 0xCE), (0xFF, 0xFF), (0x1EF, 0x1F7), (0x3A1, 0x3A1),
  (0x3AD, 0x3AD), (0x3B8, 0x3B8), (0x3D0, 0x3D0), (0x400, 0x400), (0x416, 0x416), (0x433, 0x433), (0x450, 0x450),
  (0x456, 0x456), (0x499, 0x499), (0x4AC, 0x4AF), (0x6FF, 0x703), (0x705, 0x70A), (0x70C, 0x70C), (0x714, 0x714),
  (0x71A, 0x71D), (0x73D, 0x73D), (0x73F, 0x73F), (0x775, 0x775), (0x778, 0x778), (0x782, 0x783), (0x789, 0x789),
  (0x795, 0x795)]

def inRanges (l : List (UInt16 × UInt16)) (a : UInt16) : Bool := l.any fun r => r.1 ≤ a && a ≤ r.2

/-- The return addresses on the stack at `$B0E9`: `$AEF6` in the game engine and `$8178`, less 1. -/
def moveStack : Cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81])]

def moveCut (g : Global) : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF7 && b.p.sub (.set flags) && (((0x0E, VS.set [8]) :: moveStack).all fun c => (known g b c.1).sub c.2) &&
    b.cells.all fun c => decide (c.1 < 0x800)
  after b := [{ b with
    pc := 0xB15A, a := .top, x := .top, y := .top, p := .set flags,
    cells := b.cells.filter fun c => !inRanges moveRanges c.1 }]

/-- `ImpedePlayerMove`, `$DF4B` to `$DF81`: Mario is moved a pixel out of the wall and stopped, unless he is leaving it. -/
def pushCut : Cut where
  pc := 0xDF4B
  pre b := b.p.sub (.set flags)
  after b := [{ b with
    pc := 0xDF81, a := .top, x := .top, y := .top, p := .set flags,
    cells := b.cells.filter fun c => ![0, 0x57, 0x6D, 0x86, 0x785].contains c.1 }]

/-- A frame starts in normal control. -/
def normalStart : Cells := [(0x0E, .set [8]), (0x70B, .set [0])]

/-- Mario's cells that only his routine and the push out of a wall write: his position and the edges of the screen. -/
def body : List UInt16 := [0x6D, 0x86, 0x400, 0x71B, 0x71D, 0x3A1]

/-- What his routine remembers from frame to frame: his facing and moving direction, the fraction and the size of his
speed, whether he runs, his gravity, and the pause flag of a change of size. -/
def habit : List UInt16 := [0x33, 0x45, 0x700, 0x703, 0x705, 0x70A, 0x70B]

/-- Up to his routine nothing is done to Mario. -/
def beforeMove : Follow where
  held := loading.held ++ body ++ habit ++ [0x0E, 0x1D, 0x57, 0x9F, 0x433]
  solo := true

/-- During the collision with the background his forward speed changes only in the push. -/
def colliding : Follow where
  held := loading.held ++ body ++ habit ++ [0x57]
  loose := [(0x9F, .set [0, 1, 0xFC, 0xFE]), (0x433, .set [0]), (0x1D, .set [0, 1, 2]), (0x0E, .set [0, 1, 2, 3, 4, 5, 6, 7, 9, 0xA, 0xB, 0xC])]

/-- Behind it his speeds are only ever set to these. -/
def afterMove : Follow where
  held := loading.held ++ body ++ habit
  loose := (0x57, .set [0]) :: colliding.loose

/-- The return from the collision with the background. Nothing happens here; the mode changes. -/
def markCut : Cut where
  pc := 0xB15D
  pre _ := true
  after b := [b]

def normalCuts (g : Global) (q : Proc) : List (Cut × Follow) :=
  [(moveCut g, colliding), (pushCut, colliding), (markCut, afterMove), (loadCut g q, afterMove)]

end Smb.Sum

import Smb.Sum.Check
import Smb.Sum.Stages
open Smb Smb.Abs Smb.Abs.Config Smb.Sum

/-! The side conditions of `Smb.Mach.boxM` and `Smb.Level.stepBoxOk`, copied so that this tool need not link the proofs. -/

def dummyOf (bse a : UInt16) : UInt16 := bse &&& 0xFF00 ||| a &&& 0x00FF
def isCtrl (a : UInt16) : Bool := 0x2000 ≤ a && a < 0x4000 && a &&& 7 == 0
def storeOk (a : UInt16) (v : UInt8) : Bool := (a != 0x4015 || v &&& 0x10 == 0) && (a != 0x4014 || v != 0x40)
def idxOk (bse : UInt16) (i : UInt8) : Bool :=
  bse + i.toUInt16 != 0x4015 && dummyOf bse (bse + i.toUInt16) != 0x4015
def ioOkBox (rom : UInt16 → UInt8) (b : Box) : Bool :=
  let bse := base (rom (b.pc + 1)) (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .store .a .abs => b.a.elems.all (storeOk bse)
  | .store .x .abs => b.x.elems.all (storeOk bse)
  | .store .y .abs => b.y.elems.all (storeOk bse)
  | .store .a .absx => b.x.elems.all fun x =>
      dummyOf bse (bse + x.toUInt16) != 0x4015 && b.a.elems.all (storeOk (bse + x.toUInt16))
  | _ => false
def loadOkBox (rom : UInt16 → UInt8) (g : Global) (b : Box) : Bool :=
  let b1 := rom (b.pc + 1)
  let bse := base b1 (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .load _ .abs => bse != 0x4015
  | .load _ .absx => b.x.elems.all (idxOk bse)
  | .load _ .absy => b.y.elems.all (idxOk bse)
  | .load .a .indy => (readVS rom g b (b1 + 1).toUInt16).elems.all fun hi => hi != 0x3F && hi != 0x40
  | _ => false
def boxM (rom : UInt16 → UInt8) (prot : UInt16 → Bool) (g : Global) (T : Table) (b : Box) : Bool :=
  (loadBox rom g T b && loadOkBox rom g b) || checkBox rom prot g T b || (ioBox rom g T b && ioOkBox rom b)
def placeOk (rom : UInt16 → UInt8) (b : Box) : Bool :=
  let op := rom b.pc
  let a := base (rom (b.pc + 1)) (rom (b.pc + 2))
  b.pc != 0x90CC && b.pc != 0x8057 && 0x8000 ≤ b.pc && b.pc ≤ 0xFFF0 &&
  !([0x0E, 0x2E, 0x4E, 0x6E, 0xCE, 0xEE].contains op && isCtrl a) &&
  (![0x1E, 0x3E, 0x5E, 0x7E, 0xDE, 0xFE].contains op || (List.range 256).all fun n =>
    !b.x.mem n.toUInt8 || !isCtrl (a + n.toUInt8.toUInt16))

def sh (v : VS) : String := if v.elems.length > 24 then s!"many{v.elems.length}" else toString v.elems

/-- A region in parts, with the cuts `js` between them. `pend` are boxes that wait at a later cut. -/
partial def chain (rom : UInt16 → UInt8) (o : Opts) (cfg : Cfg) (exits : List UInt16) (sOut : UInt8) (m : Follow) (es : List Box)
    (js : List (Cut × Follow)) (pend : List Box) (upto : Nat := 99) (see : List UInt16 := []) : IO Unit := do
  if upto == 0 then return
  let mut pend := pend
  if !es.isEmpty then
    let t0 ← IO.monoMsNow
    let o := { o with loose := m.loose }
    let ex := exits ++ js.map (·.1.pc)
    let r := solve { cfg with widenAfter := 400, exit := fun a => ex.contains a } o es
    let t1 ← IO.monoMsNow
    IO.println s!"part from {es.map fun b => (hex b.pc.toNat, hex b.s.toNat, b.cells.length)}: {r.boxes.size} boxes, {r.insts.size} insts, finished {r.finished}, {t1 - t0} ms"
    for (pc, m) in r.alarms do IO.println s!"alarm {hex pc.toNat} {m}"
    let A := ex.tail!
    let E := o.extPieces fun f => match r.insts.find? (·.f == f) with | some t => t.s | none => 0
    let ps := build r o rom es [ex.head!] sOut A E
    let heads := headsOf o.forks ps
    let cand := candAt r.g (candOf r.g ps)
    let stepOk := fun prot T b => boxM rom prot r.g T b && placeOk rom b
    let bad := ((List.range 10).map fun t => Task.spawn fun _ => (List.range ps.size).filter fun i => i % 10 == t && E.size ≤ i &&
      !procOk stepOk o.rels A o.forks r.g heads cand [0x770, 0x772, 0x75F, 0x75C] ps i).flatMap Task.get
    let p := ps[ps.size - 1]!
    IO.println s!"pieces {ps.size}, failing {bad.length} {bad.take 5 |>.map fun i => ps[i]!.entries.map fun b => hex b.pc.toNat}"
    let mut said : List UInt16 := []
    for i in bad do
      let p := ps[i]!
      if !see.isEmpty then
        IO.println s!"   keeps {p.keeps} owns {p.owns}"
        for b in p.entries ++ p.exits.take 6 do IO.println s!"   at {hex b.pc.toNat} s={hex b.s.toNat} {see.map fun a => (hex a.toNat, sh (known r.g b a))}"
      if !p.entries.all (entryIn r.g p.T) then IO.println s!"   an entry is not in the table"
      for l in p.T do
        for b in l do
          if A.contains b.pc then
            if !p.aborts.any (Box.le r.g b) then IO.println s!"   abort {hex b.pc.toNat}"
          else if p.isExit b.pc b.s then pure ()
          else if p.isCall heads b.pc b.s then
            for c in forkAll o.rels p.keeps o.forks r.g b do
              if !((cand c).any fun j => decide (j < i) && callOk r.g heads p ps[j]! c && within ps[j]! p && relsOk o.rels r.g p ps[j]! c) then
                for j in ((cand c).filter (· < i)).take 1 do
                  let q := ps[j]!
                  IO.println s!"   entry fits {q.entries.any (Box.le r.g c)}"
                  for x in q.exits do
                    let ds := p.T.at x.pc
                    if !(past r.g x || ds.any fun d => afterCall r.g q c x d && !p.isCall heads d.pc d.s) then
                      IO.println s!"    exit {hex x.pc.toNat} {hex x.s.toNat}"
                      for d in ds.take 2 do IO.println s!"      misses {(d.s == x.s, x.a.sub d.a, x.x.sub d.x, x.y.sub d.y, x.p.sub d.p)} {(d.cells.filter fun e => !(cellCovered r.g x [] e || (q.prot e.1 && cellCovered r.g c [] e))).map fun e => (hex e.1.toNat, sh e.2, sh (known r.g x e.1), sh (known r.g c e.1), q.prot e.1)}"
                  for x in q.aborts do
                    if !(p.aborts.any fun d => afterCall r.g q c x d) then IO.println s!"    abort {hex x.pc.toNat} {hex x.s.toNat}"
                IO.println s!"   call {hex c.pc.toNat} s={hex c.s.toNat} a={sh c.a} x={sh c.x} y={sh c.y} of {(cand c).map fun j => (j, i, callOk r.g heads p ps[j]! c, within ps[j]! p, relsOk o.rels r.g p ps[j]! c)} cells {c.cells.map fun d => (hex d.1.toNat, sh d.2)}"
          if !(A.contains b.pc || p.isExit b.pc b.s || p.isCall heads b.pc b.s) && !said.contains b.pc then
            if !(stepOk (p.protStep o.rels) p.T b || resetOk stepOk o.rels r.g p b) then
              said := b.pc :: said
              IO.println s!"   step {hex b.pc.toNat} a={sh b.a} x={sh b.x} y={sh b.y} in {p.entries.map fun b => hex b.pc.toNat}"
              for l in p.T do
               for d in l do
                if b.pc < d.pc && d.pc ≤ b.pc + 3 then
                  IO.println s!"      to {hex d.pc.toNat} {m.loose.map fun c => (hex c.1.toNat, sh (known r.g d c.1), (known r.g d c.1).sub c.2)}"
    IO.println s!"grown {(r.growth.map (·.2)).eraseDups.map fun a => hex a.toNat}"
    IO.println s!"entries {es.all fun e => p.entries.any (Box.le r.g e)} held cells written {m.held.filter (fun a => !p.prot a) |>.map fun a => hex a.toNat} loose {p.gives m.loose} keeps {p.keeps} owns {p.owns}"
    -- which instructions write a held zero-page cell that the part does not leave alone
    for a in m.held.filter fun a => !p.prot a && a < 0x100 do
      for q in ps do for l in q.T do for b in l do
        if [0x84, 0x85, 0x86, 0xE6, 0xC6].contains (rom b.pc) && (rom (b.pc + 1)).toUInt16 == a then
          IO.println s!"   {hex b.pc.toNat} writes {hex a.toNat} = {sh (known r.g b a)} a={sh b.a} s={hex b.s.toNat} in {q.entries.map fun e => (hex e.pc.toNat, sh (known r.g e a))}"
    IO.println s!"exits {p.exits.map fun b => (hex b.pc.toNat, hex b.s.toNat, sh b.a, b.p.elems.length, sh (known r.g b 0x340), sh (known r.g b 0x773))}"
    IO.println s!"aborts {p.aborts.map fun b => (hex b.pc.toNat, hex b.s.toNat, sh b.a, b.p.elems.length, sh (known r.g b 0x340), sh (known r.g b 0x773), js.all fun j => j.1.pc != b.pc || j.1.pre b)}"
    if !see.isEmpty then for b in p.exits ++ p.aborts do
      IO.println s!"  at {hex b.pc.toNat} s={hex b.s.toNat} {see.map fun a => (hex a.toNat, sh (known r.g b a))}"
    for b in p.aborts do
      if b.pc == 0xDD07 then IO.println s!"probe s={hex b.s.toNat} y={sh b.y} x={sh b.x} ce={sh (known r.g b 0xCE)} eb={sh (known r.g b 0xEB)} cells {b.cells.map fun c => (hex c.1.toNat, sh c.2)}"
    (← IO.getStdout).flush
    pend := pend ++ p.aborts.filter fun b => js.any (·.1.pc == b.pc)
  match js with
  | [] => pure ()
  | j :: js => chain rom { o with rootS := some j.1.root } cfg exits sOut j.2 ((pend.filter (·.pc == j.1.pc)).flatMap j.1.after) js (pend.filter (·.pc != j.1.pc)) (upto - 1) see

/-- `dead PC CELL=VALUES ..`: a cut where every box must have these cells in these sets, and that stops it
(`Smb.Level.Play.deadCut`; the Lean check takes the same list in the theorem that uses it). -/
def deadOf (l : String) : Option (UInt16 × List (UInt16 × VS)) :=
  match (l.splitOn " ").filter (· != "") with
  | "dead" :: pc :: cs => some (UInt16.ofNat (hx pc), cs.filterMap fun w => match w.splitOn "=" with
      | [a, vs] => some (UInt16.ofNat (hx a), Config.parseVals (vs.splitOn ","))
      | _ => none)
  | _ => none

def deadCutT (g : Global) (d : UInt16 × List (UInt16 × VS)) : Cut where
  pc := d.1
  pre b := d.2.all fun e => (known g b e.1).sub e.2
  after _ := []

/-- With the line `probe`, the call of the block-buffer probe for the right foot, `$DD07` to `$DD0A`, is a cut that never
returns the tile `$11`, the right half of an enterable pipe's top (`Smb.Level.Play.probeCut`, copied). -/
def probeCutT (g : Global) : Cut where
  pc := 0xDD07
  root := 0xF5
  pre b := b.s == 0xF4 && b.p.sub (.set flags) && b.y.sub (.set [1, 8, 15]) &&
    (known g b 0xCE).sub (.set ((List.range 0xD0).map Nat.toUInt8)) && b.cells.all fun c => decide (c.1 < 0x800)
  after b :=
    let tiles := (List.range 256).map Nat.toUInt8 |>.filter fun v => v != 0x11 &&
      (List.range 0x1A0).any fun i => (gAt g (0x500 + i.toUInt16)).mem v
    let new : Cells := [(2, .set ((List.range 13).map fun i => (16 * i).toUInt8)), (3, .set tiles), (4, .set ((List.range 16).map Nat.toUInt8)),
      (6, .set ((List.range 16).map Nat.toUInt8 ++ (List.range 16).map fun i => (0xD0 + i).toUInt8)), (7, .set [5])]
    [{ b with
      pc := 0xDD0A, a := .set tiles, x := .set [0], y := .set [2, 9, 16], p := .set flags,
      cells := new ++ b.cells.filter fun c => !(2 ≤ c.1 && c.1 ≤ 7 || 0x1EF ≤ c.1 && c.1 ≤ 0x1F4) }]

/-! ### Freely chosen cuts: `go MODE`, then lines `at NAME MODE`

A mode is `HELD|LOOSE`, for example `71a,71c|e=6,9;747=ff`. Names: `move`, `probe`, `push`, `mark`, `load`, `mark:PC` (nothing
happens there), `tick` (`$80F6` to `$811B` with `$747` at least 2), `inc` (`$8119`), `size` (Mario's routine with `$70B` set), `hit:VALUES` (`$D948`, `$0E` gets one of them).
`show CELLS` prints these cells in the boxes that wait at a cut. -/

def modeOf (w : String) : Follow :=
  match w.splitOn "|" with
  | h :: t => { held := (h.splitOn ",").filter (· != "") |>.map fun a => UInt16.ofNat (hx a), loose := (t.headD "").splitOn ";" |>.filterMap fun e =>
      match e.splitOn "=" with
      | [a, vs] => some (UInt16.ofNat (hx a), if vs == "" then .set [] else Config.parseVals (vs.splitOn ","))
      | _ => none }
  | [] => { held := [] }

def main (args : List String) : IO UInt32 := do
  let [romPath, cfgPath] := args | do IO.eprintln "usage: smbsum ROM CONFIG"; return 2
  let bytes ← IO.FS.readBinFile romPath
  let prg := bytes.extract 16 (16 + 0x8000)
  let rom : UInt16 → UInt8 := fun a => prg.get! (a &&& 0x7FFF).toNat
  let full ← IO.FS.readFile cfgPath
  let words := (full.splitOn "\n").map fun l => (l.splitOn " ").filter (· != "")
  let deads := (full.splitOn "\n").filterMap deadOf
  let probe := (full.splitOn "\n").contains "probe"
  -- `upto N`: only the first N parts of the frame
  let upto := match (full.splitOn "\n").find? (·.startsWith "upto ") with | some l => (l.drop 5).toString.trimAscii.toString.toNat! | none => 99
  let full := "\n".intercalate ((full.splitOn "\n").filter fun l => (deadOf l).isNone && l != "probe" && !l.startsWith "upto " && !l.startsWith "go " && !l.startsWith "at " && !l.startsWith "show ")
  let rootS := match (full.splitOn "\n").find? (·.startsWith "sout ") with | some l => UInt8.ofNat (hx ((l.drop 5).toString.trimAscii.toString)) | none => 0xF9
  let (o, txt) := parseOpts ("\n".intercalate ((full.splitOn "\n").filter fun l => !l.startsWith "sout "))
  -- with the line `summary`, the external pieces are what this region is to prove
  let sumOf := (txt.splitOn "\n").contains "summary"
  let oE := o
  let o := { o with trace := true, ext := if sumOf then [] else o.ext }
  let txt0 := txt
  let txt := "\n".intercalate ((txt.splitOn "\n").filter fun l => l != "summary" && l != "second" && l != "normal")
  let c ← match parseChecked txt with
    | .ok c => pure c
    | .error e => do IO.eprintln e; return 2
  let cfg := c.cfg rom c.globals c.track
  -- the area's stops count as exits; the last `exit` line stays the region's end
  let ex := c.exit ++ o.stops.filter (!c.exit.contains ·)
  let cfg := { cfg with exit := fun a => ex.contains a }
  if (txt0.splitOn "\n").contains "second" then
    chain rom o cfg ex rootS loading c.entries [(scrollCut, loading), (loadCut c.globals (o.extPieces fun _ => 0xF7)[0]!, loading)] []
    return 0
  -- with the line `normal`, a frame that starts in normal control, in parts between its cuts
  if (txt0.splitOn "\n").contains "normal" then
    let es := c.entries.map fun e => { e with cells := normalStart.foldl (fun l d => Cells.set l d.1 d.2) e.cells }
    let cuts := normalCuts c.globals (o.extPieces fun _ => 0xF7)[0]!
    let cuts := cuts.take 1 ++ (if probe then [(probeCutT c.globals, colliding)] else []) ++ deads.map (fun d => (deadCutT c.globals d, colliding)) ++ cuts.drop 1
    chain rom o cfg ex rootS beforeMove es cuts [] upto
    return 0
  if let some first := words.findSome? fun | "go" :: m => some (modeOf (m.headD "")) | _ => none then
    let g := c.globals
    let cuts := words.filterMap fun
      | "at" :: n :: m =>
        let m := modeOf (m.headD "")
        (match n.splitOn ":" with
          | ["move"] => some (moveCutAt g [8, 0xA]) | ["probe"] => some (probeCutT g) | ["push"] => some pushCut | ["mark"] => some markCut
          | ["load"] => some (loadCut g (o.extPieces fun _ => 0xF7)[0]!) | ["tick"] => some (tickCut g) | ["pause"] => some (pauseCut g) | ["anim"] => some (animCut g) | ["inc"] => some (incCut g)
          | ["size"] => some (sizeCut g [0xA]) | ["scroll"] => some scrollCut | ["hit", vs] => some (hitCut g (vs.splitOn "," |>.map fun v => UInt8.ofNat (hx v)))
          | ["mark", pc] => some (markAt (UInt16.ofNat (hx pc))) | _ => none).map (·, m)
      | _ => none
    chain rom o cfg ex rootS first c.entries cuts [] upto ((words.findSome? fun | "show" :: l => some (l.map fun a => UInt16.ofNat (hx a)) | _ => none).getD [])
    return 0
  let t0 ← IO.monoMsNow
  let r := solve { cfg with widenAfter := 400 } o c.entries
  let es := c.entries
  let t1 ← IO.monoMsNow
  IO.println s!"finished {r.finished} boxes {r.boxes.size} insts {r.insts.size} steps {r.steps} alarm sites {r.alarms.length} {t1 - t0} ms"
  for (pc, m) in r.alarms do IO.println s!"{hex pc.toNat} {m}"
  let per := r.boxes.foldl (init := (∅ : Std.HashMap (Nat × UInt16) Nat)) fun m (i, b) => m.alter (i, b.pc) fun o => some (o.getD 0 + 1)
  for ((i, pc), n) in (per.toArray.qsort fun a b => a.2 > b.2).toList.take 12 do
    IO.println s!"busy {n} boxes at {hex pc.toNat} of {hex r.insts[i]!.f.toNat} {(r.insts[i]!.key.drop 2).map fun u => hex u.toNat 2}"
  (← IO.getStdout).flush
  if c.noCheck == false && r.finished && r.alarms.isEmpty then
    let t2 ← IO.monoMsNow
    let root := ex.head!
    let A := ex.tail!
    let sOut := rootS
    let E := o.extPieces fun f => match r.insts.find? (·.f == f) with | some t => t.s | none => 0
    let ps := build r o rom es [root] sOut A E
    let heads := headsOf o.forks ps
    let cd := candOf r.g ps
    let cand := candAt r.g cd
    let stepOk := fun prot T b => boxM rom prot r.g T b && placeOk rom b
    let mut bad := 0
    let good := (List.range 10).map fun t => Task.spawn fun _ => (List.range ps.size).filter fun i => i % 10 == t && E.size ≤ i &&
      !procOk stepOk o.rels A o.forks r.g heads cand [0x770, 0x772, 0x75F, 0x75C] ps i
    for i in (good.flatMap Task.get) do
      if !procOk stepOk o.rels A o.forks r.g heads cand [0x770, 0x772, 0x75F, 0x75C] ps i then
        bad := bad + 1
        if bad ≤ 12 then
          let p := ps[i]!
          let tied := p.keeps.flatMap fun n => o.rels[n]!.cells
          let prot := fun a => p.prot a || tied.contains a
          IO.println s!"piece {i} fails: {p.entries.map fun e => hex e.pc.toNat} s={p.s} keeps {p.keeps} owns {p.owns} aborts {p.aborts.length} entry {p.entries.all (entryIn r.g p.T)}"
          let mut shown := 0
          for l in p.T do
            for b in l do
              let (ok, why) := if A.contains b.pc then (p.aborts.any (Box.le r.g b) && p.owns.isEmpty, "abort")
                else if p.isExit b.pc b.s then (past r.g b || p.exits.any (Box.le r.g b) && p.owns.all fun n => rowIn r.g o.rels[n]! b, "exit")
                else if p.isCall heads b.pc b.s then
                  let fk := forkAll o.rels p.keeps o.forks r.g b
                  let badf := fk.filter fun b => !((cand b).any fun j => decide (j < i) && within ps[j]! p && relsOk o.rels r.g p ps[j]! b && callOk r.g heads p ps[j]! b)
                  (badf.isEmpty, s!"call forks {fk.length} bad {badf.length}: entries {badf.take 3 |>.map fun b => ((cand b).filter fun j => ps[j]!.entries.any (Box.le r.g b)).map fun j => (j, within ps[j]! p, relsOk o.rels r.g p ps[j]! b, callOk r.g heads p ps[j]! b)}")
                else (stepOk prot p.T b || resetOk stepOk o.rels r.g p b, if boxM rom prot r.g p.T b then "place" else "step")
              if !ok && shown < 4 then
                shown := shown + 1
                IO.println s!"   box {hex b.pc.toNat} s={b.s} {why} a={b.a.elems.length} x={b.x.elems.length} y={b.y.elems.length} {if why == "exit" then toString (p.owns.map fun n => o.rels[n]!.cells.map fun c => (hex c.toNat 3, sh (known r.g b c))) else ""}"
    let p := ps[ps.size - 1]!
    let mut seen : List UInt16 := []
    for q in ps do
      for e in q.entries do
        if !bufOk r.g q && q.keeps.all (fun n => !o.rels[n]!.buf) && !seen.contains e.pc then
          seen := e.pc :: seen
          for x in q.exits ++ q.aborts do
            if !(past r.g x || ((bufPart r.g q e x 0x300 0x36 52 false || bufFresh r.g x 0x300 52) && (bufPart r.g q e x 0x340 0x23 33 true || bufFresh r.g x 0x340 33))) then
              let v := match known r.g e 0x300 with | .set [v] => v.toNat | _ => 255
              IO.println s!"buf {hex e.pc.toNat}: 300 {sh (known r.g e 0x300)} to {sh (known r.g x 0x300)}, 340 {sh (known r.g e 0x340)} to {sh (known r.g x 0x340)}, ok {bufPart r.g q e x 0x300 0x36 52 false} {bufPart r.g q e x 0x340 0x23 33 true} end {chainB r.g x 0x301 53 v} before {(List.range v).all fun j => q.prot (0x301 + j.toUInt16)} bytes {(List.range 12).map fun j => sh (known r.g x (0x301 + (v + j).toUInt16))} fresh {chainB r.g x 0x301 53 0} from 0 {(List.range 48).map fun j => sh (known r.g x (0x301 + j.toUInt16))}"
    IO.println s!"root entries {p.entries.map fun b => (hex b.pc.toNat, hex b.s.toNat, b.a.elems.length, b.x.elems.length, b.y.elems.length, b.p.elems.length, b.cells.map fun c => (hex c.1.toNat, sh c.2))}"
    IO.println s!"root exits {p.exits.map fun b => (hex b.pc.toNat, hex b.s.toNat, sh (known r.g b 0), sh (known r.g b 1), sh (known r.g b 0x340), sh (known r.g b 0x773), b.p.elems.length)} saved {[0x1FC, 0x1FD, 0x1FE, 0x1FF].map p.prot} aborts {p.aborts.map fun b => (hex b.pc.toNat, hex b.s.toNat)} keeps {p.keeps} owns {p.owns}"
    if sumOf then
      let cd := candOf r.g ps
      for q in oE.extPieces (fun f => match r.insts.find? (·.f == f) with | some t => t.s | none => 0) do
        IO.println s!"summary {sums o.rels o.forks r.g ps q}"
        for e in q.entries do
          let l := forkAll o.rels (q.keeps ++ q.owns) o.forks r.g e
          let why := l.map fun b => ((candAt r.g cd b).map fun j =>
            let p := ps[j]!
            (j, p.entries.any (Box.le r.g b), p.exits.all (fun x => q.exits.any (Box.le r.g x)), p.aborts.isEmpty, within p q,
              (p.keeps ++ p.owns).all (q.keeps ++ q.owns).contains, (q.keeps ++ q.owns).all fun n => (p.keeps ++ p.owns).contains n || o.rels[n]!.cells.all p.prot))
          IO.println s!"cases {l.length}: {(why.filter fun l => !l.any fun x => x.2.1 && x.2.2.1 && x.2.2.2.1 && x.2.2.2.2.1 && x.2.2.2.2.2.1 && x.2.2.2.2.2.2).take 4}"
    if sumOf then
      let f := (oE.extPieces fun _ => 0).toList.map fun q => q.entries.map (·.pc)
      let bads := ps.toList.flatMap fun p => p.entries.flatMap fun e => if !f.flatten.contains e.pc then [] else
        (p.exits.filter fun x => !tick o.listEnd.1 o.listEnd.2 r.g e x).map fun x => (tickCells.map fun a => (sh (known r.g e a), sh (known r.g x a)))
      IO.println s!"ticks failing {bads.length} {bads.take 5}"
    IO.println s!"pieces {ps.size}, failing {bad}, check {(← IO.monoMsNow) - t2} ms"
  let w0 := (List.range 0x800).filter fun a => r.insts[0]!.w.get! a != 0
  let w0 := w0.foldl (fun (acc : List (Nat × Nat)) a => match acc with
      | (lo, hi) :: t => if a == hi + 1 then (lo, a) :: t else (a, a) :: acc
      | [] => [(a, a)]) []
  IO.println s!"rootw {" ".intercalate (w0.reverse.map fun (a, b) => s!"{hex a 3}-{hex b 3}")}"
  let l := r.insts.toList.toArray.qsort (fun a b => a.boxes > b.boxes)
  for i in l.toList.take 4000 do
    let w := (List.range 0x800).filter fun a => i.w.get! a != 0
    let wr := w.foldl (fun (acc : List (Nat × Nat)) a => match acc with
      | (lo, hi) :: t => if a == hi + 1 then (lo, a) :: t else (a, a) :: acc
      | [] => [(a, a)]) []
    IO.println s!"inst {hex i.f.toNat} s={hex i.s.toNat 2} key={(i.key.drop 2).map (fun u => hex u.toNat 2)} boxes {i.boxes} steps {i.steps} exits {i.exits.size} callers {i.callers.length} writes {w.length}: {(wr.reverse.take 80).map fun (a, b) => if a == b then hex a 3 else hex a 3 ++ "-" ++ hex b 3}"
  let grown := (r.growth.map (·.2)).eraseDups
  IO.println s!"grown cells {grown.map fun a => (hex a.toNat 3, (gAt r.g a).elems.length)}"
  for (a, pc) in r.writers do IO.println s!"writer {hex a.toNat 3} {hex pc.toNat}"
  if c.saveG != "" then
    let mut out := ""
    for i in [0:0x800] do
      match r.g[i]! with
      | .top => out := out ++ s!"global {hex i} top\n"
      | .set l => out := out ++ s!"global {hex i} {" ".intercalate (l.map (fun v => hex v.toNat 2))}\n"
    IO.FS.writeFile c.saveG out
  for a in c.dump do
    for (i, b) in r.boxes do
      if b.pc == a then
        let sh := fun (v : VS) => if v.elems.length > 24 then s!"many{v.elems.length}" else toString v.elems
        IO.println s!"dump {hex a.toNat} inst {i}:{hex r.insts[i]!.f.toNat} s={b.s} a={sh b.a} x={sh b.x} y={sh b.y} p={b.p.elems.length} {(b.cells.filter fun e => c.dumpCells.contains e.1 || e.1 < 8).map fun e => (hex e.1.toNat 3, sh e.2)}"
  return 0

import Smb.Level.Calls

/-!
# Play in one area of a level: the memory condition, and what a check of a region gives

An `Area` is data: a set of values for each byte (`G`), the relations `rels`, and the routines `ext` that are checked
in a file of their own. `Area.Mem` is what every gameplay frame in the area may assume and leaves in place.

A new area or level needs a new text in `tools/sum`, and for its level loader a list of loader states. The code
hints and everything in this file stay as they are.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

structure Area where
  /-- The text the rest is read from; the solver reads it again. -/
  text : String
  G : Global
  rels : Array Tie
  ext : Array Proc
  /-- The level, as `$75F` and `$75C` number it. -/
  world : UInt8 := 0
  level : UInt8 := 0
  /-- Where a frame may stop before its end: an instruction that changes the mode, the level or the area. -/
  stops : List UInt16 := []
  /-- The stops that leave the level. If there is none, the check of a frame shows that the level cannot be left here. -/
  leaves : List UInt16 := []
  /-- The goal's event besides leaving the level: play with `$0E` at one of these values (`event` lines). Empty for the
  level's own theorem. -/
  ev : List UInt8 := []
  /-- The end of the area's object list: its offset, and a column the loader has reached by then. -/
  listEnd : UInt8 := 0xFF
  lastCol : Nat := 0
  deriving Inhabited

/-- The parser wants an entry, which nothing here uses. A routine in `ext` is called with stack pointer `$F7`. The lines
`level`, `stop`, `leave` and `listend` of the text give the level's own numbers. -/
def Area.ofText (text : String) : Area :=
  let o := parseOpts ("entry 8000 FF\n" ++ text)
  { text, G := (Config.parse o.2).globals, rels := o.1.rels, ext := o.1.extPieces fun _ => 0xF7,
    world := o.1.level.1, level := o.1.level.2, stops := o.1.stops, leaves := o.1.leaves, ev := o.1.event,
    listEnd := o.1.listEnd.1, lastCol := o.1.listEnd.2 }

def V : List UInt16 := [0x8178]

/-- The cells that say the game is in the level's play mode. A frame writes none of them before it stops. -/
def K : List UInt16 := [0x770, 0x772, 0x75F, 0x75C]

def Area.Base (A : Area) (r : Ram) : Prop := r 0x770 = 1 ∧ r 0x772 = 3 ∧ r 0x75F = A.world ∧ r 0x75C = A.level

/-- The goal's event: play is in another level, or, in the level's play, `$0E` has a value of `ev`. The buffer limits are
the game's own. For World 1-1 with no `ev` this is `oneOne` (`Area.spec_oneOne`). -/
def Area.evOut (A : Area) (r : Ram) : Bool :=
  (r 0x770 == 1 && (r 0x75F != A.world || r 0x75C != A.level)) ||
    (r 0x770 == 1 && r 0x772 == 3 && r 0x75F == A.world && r 0x75C == A.level && A.ev.contains (r 0x0E))

def Area.spec (A : Area) : Spec where
  out := A.evOut
  ok := cleanRam
  out_congr r r' h := by
    unfold Area.evOut
    rw [h 0x770 (by decide), h 0x772 (by decide), h 0x75F (by decide), h 0x75C (by decide), h 0x0E (by decide)]
  ok_congr r r' h := by
    unfold cleanRam; rw [h 0x300 (by decide), h 0x340 (by decide), h 0x770 (by decide), h 0x772 (by decide)]
  out_mode r h := by
    unfold Area.evOut; rw [h]; rfl

theorem Area.spec_oneOne {A : Area} (hw : A.world = 0) (hl : A.level = 0) (he : A.ev = []) : A.spec = oneOne := by
  cases A
  simp only at hw hl he
  subst hw hl he
  unfold Area.spec oneOne
  congr 1
  funext r
  simp [Area.evOut, leftRam]

/-- The event is not in the area's memory condition: `$0E` has no value of `ev` there. -/
def Area.evOk (A : Area) : Bool := A.ev.all fun v => !(gAt A.G 0x0E).mem v

theorem Area.quiet_of {A : Area} {r : Ram} (b : A.Base r) (h : A.evOk = true) (g : (gAt A.G 0x0E).mem (r 0x0E) = true) :
    A.spec.out r = false := by
  show A.evOut r = false
  unfold Area.evOut
  rw [b.1, b.2.1, b.2.2.1, b.2.2.2]
  simp only [Area.evOk, List.all_eq_true, Bool.not_eq_true'] at h
  have : r 0x0E ∉ A.ev := fun hc => by
    have := h _ hc
    rw [g] at this; cases this
  simp [this]

/-- **The memory condition of play in an area.** -/
structure Area.Mem (A : Area) (r : Ram) : Prop where
  base : A.Base r
  glob : ∀ a, (gAt A.G a).mem (r a) = true
  rel : ∀ n, n < A.rels.size → RelOk A.rels[n]! r

/-- The two offsets that `cleanRam` limits have all the values it allows, and the event is not in the condition. -/
def Area.limitsOk (A : Area) : Bool :=
  let v := gAt A.G 0x300
  let w := gAt A.G 0x340
  A.evOk && (List.range 256).all fun n =>
    (!(decide (n.toUInt8 ≤ cleanLimit)) || v.mem n.toUInt8) && (!(decide (n.toUInt8 ≤ cleanLimit2)) || w.mem n.toUInt8)

theorem evOk_of {A : Area} (h : A.limitsOk = true) : A.evOk = true := by
  simp only [Area.limitsOk, Bool.and_eq_true] at h; exact h.1

theorem limits {A : Area} (h' : A.limitsOk = true) (r : Ram) (b : A.Base r) (ok : A.spec.ok r = true) : AssumedOk A.G r := by
  have h : cleanRam r = true := ok
  unfold cleanRam at h
  rw [b.1, b.2.1] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Area.limitsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  replace h' := h'.2
  intro i hi
  simp only [assumedCell, Bool.or_eq_true, beq_iff_eq] at hi
  have k := h' (r i).toNat (UInt8.toNat_lt _)
  rw [show (r i).toNat.toUInt8 = r i from UInt8.ofNat_toNat] at k
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at k
  rcases hi with rfl | rfl
  · exact k.1.resolve_left (not_not_intro h.1)
  · exact k.2.resolve_left (not_not_intro h.2)

theorem env {A : Area} (h : A.limitsOk = true) : Env A.spec A.G K A.Base where
  keep := fun r r' h b => ⟨(h _ (by decide)).trans b.1, (h _ (by decide)).trans b.2.1, (h _ (by decide)).trans b.2.2.1,
    (h _ (by decide)).trans b.2.2.2⟩
  lim := fun r b ok => limits h r b ok
  quiet := fun r b g => Area.quiet_of b (evOk_of h) (g 0x0E)

/-- In the area's condition the event does not show. -/
theorem Area.Mem.quiet {A : Area} {r : Ram} (m : A.Mem r) (h : A.limitsOk = true) : A.spec.out r = false :=
  Area.quiet_of m.base (evOk_of h) (m.glob 0x0E)

/-- A cell the event does not read can change. -/
theorem Area.quiet_keep {A : Area} {r r' : Ram} (q : A.spec.out r = false) (h : ∀ a ∈ Seen4, r' a = r a) :
    A.spec.out r' = false := by
  have e : A.spec.out r' = A.spec.out r := by
    show A.evOut r' = A.evOut r
    unfold Area.evOut
    rw [h 0x770 (by decide), h 0x772 (by decide), h 0x75F (by decide), h 0x75C (by decide), h 0x0E (by decide)]
  rw [e]; exact q

theorem flags_mem (p : UInt8) (h : p &&& 0x3C = 0x24) : (VS.set flags).mem p = true := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, flags, List.mem_filter, List.mem_map, List.mem_range,
    beq_iff_eq]
  exact ⟨⟨p.toNat, UInt8.toNat_lt p, UInt8.ofNat_toNat⟩, h⟩

theorem mem_flags (p : UInt8) (h : (VS.set flags).mem p = true) : p &&& 0x3C = 0x24 := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, flags, List.mem_filter, beq_iff_eq] at h
  exact h.2

/-- The pieces of a region: what the solver finds, from the area's text and the region's own hints. -/
def Area.solved (A : Area) (hints : String) (ext : Bool) (end_ : UInt16) (sOut : UInt8) (stops : List UInt16) :
    Opts × Array Proc :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := if ext then o.1 else { o.1 with ext := [] }
  (o, build (solve { c.cfg Slice.rom A.G c.track with widenAfter := 400 } o c.entries) o Slice.rom c.entries [end_]
    sOut stops (if ext then A.ext else #[]))

/-! ## A routine that gets its own file -/

/-- Checked by running it: the region's pieces pass, and the area's one external routine is a summary of them. -/
def Area.routineOk (A : Area) (hints : String) (end_ : UInt16) (sOut : UInt8) : Bool :=
  let (o, ps) := A.solved hints false end_ sOut []
  A.limitsOk && allOk (stepM V A.G) A.rels [] o.forks A.G K ps && decide (A.ext.size = 1) &&
    sums A.rels o.forks A.G ps A.ext[0]! &&
    ps.all fun p => p.entries.all fun e => !(A.ext[0]!.entries.any (·.pc == e.pc)) || p.exits.all (tick A.listEnd A.lastCol A.G e)

theorem Area.routine {A : Area} {hints : String} {end_ : UInt16} {sOut : UInt8} (h : A.routineOk hints end_ sOut = true)
    (i : Nat) (hi : i < A.ext.size) : ProcSpec A.spec V A.rels A.G A.Base A.ext[i]! := by
  simp only [Area.routineOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hall⟩, hsize⟩, hs⟩, _⟩ := h
  obtain rfl : i = 0 := by omega
  exact ProcSpec.summary (calls_sound (env hl) hall fun i hi => absurd hi (Nat.not_lt_zero i)) hs

/-- What the interrupt left on the stack. -/
def saved : List UInt16 := [0x1FD, 0x1FE, 0x1FF]

/-! ## After a change of area or a death

The rest of that handler run is short: the game engine returns at once because the mode task is no longer 3. Nothing is
kept of the area's condition, but the level stays 1-1. -/

theorem isTop_mem {v : VS} (h : isTop v = true) (u : UInt8) : v.mem u = true := by
  cases v with
  | top => rfl
  | set _ => exact absurd h (by simp [isTop])

/-- The values of `$0E` other than the event's. -/
def evSet (ev : List UInt8) : VS :=
  if ev.isEmpty then .top else .set ((List.range 256).map Nat.toUInt8 |>.filter fun v => !ev.contains v)

theorem evSet_mem {ev : List UInt8} {v : UInt8} (h : (evSet ev).mem v = true) : ev.contains v = false := by
  unfold evSet at h
  split at h
  · rename_i e; simp only [List.isEmpty_iff] at e; subst e; rfl
  · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, Bool.not_eq_true'] at h
    exact h.2

/-- The bounds after a stop: both players are in the level `w`, `l`, `$0E` has no value of the event `ev`, and nothing
else is known. -/
def lateG (w l : UInt8) (ev : List UInt8) : Global := (Array.replicate 0x800 VS.top).setIfInBounds 0x75C (.set [l]) |>.setIfInBounds 0x75F (.set [w])
  |>.setIfInBounds 0x763 (.set [l]) |>.setIfInBounds 0x766 (.set [w]) |>.setIfInBounds 0x0E (evSet ev)

theorem lateG_other (w l : UInt8) (ev : List UInt8) {a : UInt16} (ha : a ≠ 0x0E) : gAt (lateG w l ev) a = gAt (lateG w l []) a := by
  have hn : a.toNat ≠ 0x0E := fun e => ha (UInt16.toNat_inj.1 (by rw [e]; rfl))
  simp only [lateG, gAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  simp [Ne.symm hn]

theorem lateG_E (w l : UInt8) (ev : List UInt8) : gAt (lateG w l ev) 0x0E = evSet ev := by
  simp [lateG, gAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]

theorem lateG_size (w l : UInt8) (ev : List UInt8) : (lateG w l ev).size = (lateG w l []).size := by
  simp [lateG]

def only (v : VS) (u : UInt8) : Bool := match v with
  | .set [x] => x == u
  | _ => false

theorem only_mem {v : VS} {u x : UInt8} (h : only v u = true) (k : v.mem x = true) : x = u := by
  cases v with
  | top => cases h
  | set l => match l with
    | [] => cases h
    | [w] => simp only [only, beq_iff_eq, VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at h k; rw [k, h]
    | _ :: _ :: _ => cases h

theorem lateG_ok : (List.range 256).all (fun w => (List.range 256).all fun l =>
    let g := lateG w.toUInt8 l.toUInt8 []
    isTop (gAt g 0x300) && isTop (gAt g 0x340) && decide (g.size ≤ 0x800) && only (gAt g 0x75F) w.toUInt8 &&
      only (gAt g 0x75C) l.toUInt8) = true := by native_decide

theorem lateG_facts (w l : UInt8) (ev : List UInt8) : isTop (gAt (lateG w l ev) 0x300) = true ∧ isTop (gAt (lateG w l ev) 0x340) = true ∧
    (lateG w l ev).size ≤ 0x800 ∧ only (gAt (lateG w l ev) 0x75F) w = true ∧ only (gAt (lateG w l ev) 0x75C) l = true := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 lateG_ok w.toNat (List.mem_range.2 w.toNat_lt)) l.toNat
    (List.mem_range.2 l.toNat_lt)
  rw [show w.toNat.toUInt8 = w from UInt8.ofNat_toNat, show l.toNat.toUInt8 = l from UInt8.ofNat_toNat] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [lateG_other w l ev (by decide), lateG_other w l ev (by decide), lateG_size, lateG_other w l ev (by decide),
    lateG_other w l ev (by decide)]
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def lateText : String :=
  "entry 8000 FF\nroots FF\nnes\nfast\np 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7\nexit 8178\nmaxalarms 0\ntrack 770\ntrack 772\nsplitcr 772 aef6 aefe\nsplita aef9 aefd\nsplitcr 753 9282 92a9\n"

/-- From the box `b` where the frame stopped, to `$8178`: it changes nothing the interrupt left on the stack, the copy of
`$2000` stays below `$80`, and play has ended: the mode's task is 0, in mode 1 (an area is about to load) or 3 (game
over). -/
def Area.lateOk (A : Area) (b : Box) : Bool :=
  let lateG := lateG A.world A.level A.ev
  let o := (parseOpts lateText).1
  let c := Config.parse (parseOpts lateText).2
  let e := { b with cells := b.cells.filter fun d => 0x1E0 ≤ d.1 && d.1 ≤ 0x1FF || d.1 == 0x770 || d.1 == 0x772 }
  let ps := build (solve { c.cfg Slice.rom lateG c.track with widenAfter := 400 } o [e]) o Slice.rom [e] [0x8178] 0xFB []
  allOk (stepM V lateG) #[] [] o.forks lateG [0x778] ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le lateG b) && p.exits.all (fun b => b.pc == 0x8178 && b.s == 0xFB && b.p.sub (.set flags) &&
     (known lateG b 0x772).sub (.set [0]) && (known lateG b 0x770).sub (.set [1, 3])) &&
   p.aborts.isEmpty && saved.all p.prot && bufCells.all p.prot && p.prot 0x773 && (p.keeps ++ p.owns).isEmpty)

theorem zero_mem {v : VS} {u : UInt8} (h : isZero v = true) (k : v.mem u = true) : u = 0 := by
  cases v with
  | top => cases h
  | set l => match l with
    | [] => cases h
    | [w] => simp only [isZero, beq_iff_eq, VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at h k; rw [k, h]
    | _ :: _ :: _ => cases h

/-! ## A frame -/

def _root_.Smb.Sum.Follow.Still (m : Follow) (r r' : Ram) : Prop := (∀ a ∈ m.held, r' a = r a) ∧ Loose m.loose r r'

theorem _root_.Smb.Sum.Follow.Still.refl (m : Follow) (r : Ram) : m.Still r r := ⟨fun _ _ => rfl, Loose.refl _ _⟩
theorem _root_.Smb.Sum.Follow.Still.trans {m : Follow} {a b c : Ram} (h : m.Still a b) (h' : m.Still b c) : m.Still a c :=
  ⟨fun i hi => (h'.1 i hi).trans (h.1 i hi), h.2.trans h'.2⟩
theorem _root_.Smb.Sum.Follow.Still.of_same {m : Follow} {r r' : Ram} (h : ∀ a ∈ m.cells, r' a = r a) : m.Still r r' :=
  ⟨fun a ha => h a (List.mem_append_left _ ha), fun c hc => .inl (h _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩

/-- Every state at `$80E4` in which buffer 2 is empty and buffer 1 is the one to send next, and what `st` says holds. -/
def startBox (st : Cells) : Box := { extEntry 0x80E4 0xFC with cells := [(0x340, .set [0]), (0x773, .set [0])] ++ st }

/-- What a region's last piece, its root, must satisfy: it starts from each box of `E`, does to the cells of `m` only what
`m` allows, keeps every relation, and ends at `$8178`, at a stop, or at one of the cuts `js`. -/
def Area.rootOk (A : Area) (p : Proc) (m : Follow) (js : List Cut) (E : List Box) : Bool :=
  E.all (fun e => p.entries.any (Box.le A.G e)) &&
  p.exits.all (fun b => b.pc == 0x8178 && b.s == 0xFB && b.p.sub (.set flags) &&
    ((known A.G b 0x340).sub (.set [0]) || (known A.G b 0x773).sub (.set [6]))) &&
  ((saved ++ m.held).all p.prot && p.gives m.loose) &&
  (!m.solo || p.aborts.all fun b => (js.drop 1).all fun j => j.pc != b.pc) &&
  p.aborts.all (fun b => A.leaves.contains b.pc || (js.map (·.pc)).contains b.pc ||
    (b.pc != 0x8178 && A.lateOk b && (known A.G b 0x340).sub (.set [0]))) &&
  (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains

/-- The pieces of one part of a frame: from the boxes `E` to `$8178`, a stop, or a cut in `js`. `root` is the stack level of a
part behind a cut (`Cut.root`), none for the first part. -/
def Area.solvedPart (A : Area) (hints : String) (root : Option UInt8) (m : Follow) (js : List Cut) (E : List Box) : Opts × Array Proc :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with loose := m.loose }
  let o := if root.isNone then o else { o with rootS := root }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  let st := js.map (·.pc) ++ A.stops
  (o, build (solve { f with exit := fun a => a == 0x8178 || st.contains a } o E) o Slice.rom E [0x8178] 0xFB st A.ext)

def Area.partOk (A : Area) (o : Opts) (ps : Array Proc) (m : Follow) (js : List Cut) (E : List Box) : Bool :=
  allOk (stepM V A.G) A.rels (js.map (·.pc) ++ A.stops) o.forks A.G K ps A.ext.size && decide (A.ext.size < ps.size) &&
  (List.range A.ext.size).all (fun i => sums A.rels [] A.G A.ext ps[i]!) && A.rootOk ps[ps.size - 1]! m js E

/-- One part: whether its check passes, and the boxes that wait at a cut after it. -/
def Area.partRes (A : Area) (hints : String) (root : Option UInt8) (m : Follow) (js : List Cut) (E pend : List Box) : Bool × List Box :=
  if E.isEmpty then (true, pend) else
  let (o, ps) := A.solvedPart hints root m js E
  (A.partOk o ps m js E, pend ++ ps[ps.size - 1]!.aborts.filter fun b => (js.map (·.pc)).contains b.pc)

/-- The parts of a frame: from `E` to the first cut, from there to the next, and so on. Each cut comes with the mode of
the part behind it. `pend` are boxes that wait at a cut already. -/
def Area.chainOk (A : Area) (hints : String) : Option UInt8 → Follow → List (Cut × Follow) → List Box → List Box → Bool
  | root, m, [], E, pend => (A.partRes hints root m [] E pend).1 && pend.isEmpty
  | root, m, j :: js, E, pend =>
    let r := A.partRes hints root m (j.1 :: js.map (·.1)) E pend
    let now := r.2.filter (·.pc == j.1.pc)
    r.1 && now.all j.1.pre && A.chainOk hints (some j.1.root) j.2 js (now.flatMap j.1.after) (r.2.filter (·.pc != j.1.pc))

/-- Checked by running it: the pieces of `$80E4` to `$8178` pass, given the external routines, in parts between the
cuts `js`, from every state in which `st` holds. -/
def Area.frameOk (A : Area) (hints : String) (st : Cells) (m : Follow) (js : List (Cut × Follow)) : Bool :=
  A.limitsOk && A.chainOk hints none m js [startBox st] [] &&
  (List.range A.rels.size).any (fun n => A.rels[n]!.buf) &&
  (List.range 0x800).all (fun a => (gAt A.G a.toUInt16).sub (gAt (lateG A.world A.level A.ev) a.toUInt16)) &&
  (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) && decide (A.G.size ≤ 0x800)

/-- What is left of the level after a change of area or a death: still the same level, the buffers fit to send, and the
game is at the first task of a mode. -/
structure Area.Late (A : Area) (r : Ram) : Prop where
  world : r 0x75F = A.world
  level : r 0x75C = A.level
  ctrl : r 0x778 < 0x80
  bufs : Committed.Committed 52 33 r
  empty : r 0x340 = 0
  /-- Play has ended. During play the task is 3, so no state of play is one of these. -/
  task : r 0x772 = 0
  mode : r 0x770 = 1 ∨ r 0x770 = 3

/-- How the cells that are followed change over a run through some of the cuts, in order: between the cuts as the modes
allow, and at each cut that is passed as it says. A `solo` part that does not reach the next cut reaches none. -/
def Trail : Follow → List ((Ram → Ram → Prop) × Follow) → Ram → Ram → Prop
  | m, [], r, r' => m.Still r r'
  | m, e :: es, r, r' => cond m.solo (m.Still r r') (Trail m es r r') ∨ ∃ a b, m.Still r a ∧ e.1 a b ∧ Trail e.2 es b r'

theorem Trail.still {m : Follow} {r r' : Ram} (h : m.Still r r') : ∀ es, Trail m es r r'
  | [] => h
  | _ :: es => Or.inl (match m.solo with
    | false => still h es
    | true => h)

theorem Trail.after {m : Follow} {r r1 r' : Ram} (h : m.Still r r1) : ∀ {es}, Trail m es r1 r' → Trail m es r r'
  | [], t => h.trans t
  | _ :: _, .inl t => .inl (match m.solo, t with
    | false, t => Trail.after h t
    | true, t => h.trans t)
  | _ :: _, .inr ⟨a, b, s, e, t⟩ => .inr ⟨a, b, h.trans s, e, t⟩

/-- How a frame that starts with RAM `r` ends. At `$8178`: with the memory condition again, and with buffer 2 empty or the
one to send next; or after a change of area or a death. Or at the instruction that leaves the level. -/
inductive Area.Done (A : Area) (m : Follow) (es : List ((Ram → Ram → Prop) × Follow)) (r : Ram) (c : Plan.Core) : Prop
  | play (here : At 0x8178 0xFB c) (flags : c.p.regs.p &&& 0x3C = 0x24) (mem : A.Mem c.p.ram)
      (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (same : ∀ a ∈ saved, c.p.ram a = r a) (trail : Trail m es r c.p.ram)
  | late (here : At 0x8178 0xFB c) (flags : c.p.regs.p &&& 0x3C = 0x24) (late : A.Late c.p.ram)
      (same : ∀ a ∈ saved, c.p.ram a = r a)
  | leaves (pc : c.p.regs.pc ∈ A.leaves)

theorem Area.Done.after {A : Area} {m : Follow} {es : List ((Ram → Ram → Prop) × Follow)} {r r1 : Ram} {c : Plan.Core}
    (d : A.Done m es r1 c) (s : ∀ a ∈ saved, r1 a = r a) (h : m.Still r r1) : A.Done m es r c := by
  cases d with
  | play a b d e f g => exact .play a b d e (fun x hx => (f x hx).trans (s x hx)) (g.after h)
  | late a b d f => exact .late a b d fun x hx => (f x hx).trans (s x hx)
  | leaves h => exact .leaves h

theorem lateEnv (A : Area) : Env A.spec (lateG A.world A.level A.ev) [0x778] fun r => r 0x778 < 0x80 where
  keep := fun r r' h b => by rw [h _ (by decide)]; exact b
  lim := fun r _ _ i hi => by
    simp only [assumedCell, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with rfl | rfl
    · exact isTop_mem (lateG_facts _ _ _).1 _
    · exact isTop_mem (lateG_facts _ _ _).2.1 _
  quiet := fun r _ g => by
    have h1 : r 0x75C = A.level := only_mem (lateG_facts _ _ _).2.2.2.2 (g 0x75C)
    have h2 : r 0x75F = A.world := only_mem (lateG_facts _ _ _).2.2.2.1 (g 0x75F)
    have h3 : r 0x0E ∉ A.ev := fun hc => by
      have := evSet_mem (by rw [← lateG_E A.world A.level A.ev]; exact g 0x0E)
      rw [List.contains_iff_mem.2 hc] at this; cases this
    show A.evOut r = false
    unfold Area.evOut
    rw [h1, h2]; simp [h3]

/-- From a stop to `$8178`. -/
theorem late {A : Area} {b : Box} (hp : A.lateOk b = true) {c : Plan.Core} (code : Code Slice.rom c.p) (off : c.ctrl &&& 0x80 = 0)
    (hold : Holds (fun _ => true) (lateG A.world A.level A.ev) c.p.ram b c.p) (ctrl : c.p.ram 0x778 < 0x80)
    (bufs : Committed.Committed 52 33 c.p.ram) (empty : c.p.ram 0x340 = 0) :
    Thru A.spec V c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ A.Late c'.p.ram ∧
      ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  simp only [Area.lateOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hbf⟩, h7⟩, hk⟩⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
    at hent hex hab hsv hbf hk
  obtain ⟨e, he, hle⟩ := hent
  have hc := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  refine (calls_sound (lateEnv A) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c code off ctrl
    (fun n hn => by rw [hk] at hn; exact absurd hn List.not_mem_nil)
    ⟨e, he, { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, _⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hex x hx
    exact ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨only_mem (lateG_facts _ _ _).2.2.2.1 (hh.glob 0x75F), only_mem (lateG_facts _ _ _).2.2.2.2 (hh.glob 0x75C), by rw [hh.frame _ (hc _ (List.mem_singleton.2 rfl))]; exact ctrl,
        committed_same (fun a ha => hh.frame a (hbf a (bufCells_in ha))) bufs,
        (hh.frame _ (hbf _ (by decide))).trans empty,
        by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x772),
        by simpa [VS.mem] using VS.sub_sound h5 (known_mem hh 0x770)⟩, fun a ha => hh.frame a (hsv a ha)⟩
  · rw [hab] at hx; exact absurd hx List.not_mem_nil

theorem gAt_out {g : Global} (h : g.size ≤ 0x800) {a : UInt16} (ha : ¬ a < 0x800) : gAt g a = .top := by
  unfold gAt
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none, Option.getD_none]
  have l2 : 0x800 ≤ a.toNat := by rw [UInt16.lt_iff_toNat_lt] at ha; simpa using ha
  omega

theorem Thru.here {S : Spec} {V : List UInt16} {c : Plan.Core} {Q : Plan.Core → Prop} (hb : c.p.bad = false)
    (hq : S.out c.p.ram = false) (q : Q c) : Thru S V c Q := fun δ _ t e k _ => by
  subst e
  exact Or.inr ⟨0, Nat.zero_le _, ⟨fun j hj => by rw [Nat.le_zero.1 hj]; exact hb,
    fun j hj => by rw [Nat.le_zero.1 hj]; exact hq, fun j hj => by omega, fun j hj => by omega⟩, q⟩

/-- A state in the middle of a frame, as the box `x` describes it. -/
structure Area.Fit (A : Area) (x : Box) (c : Plan.Core) : Prop where
  code : Code Slice.rom c.p
  ctrl : c.ctrl &&& 0x80 = 0
  hold : Holds (fun _ => true) A.G c.p.ram x c.p
  mem : A.Mem c.p.ram

/-- A cut with its proof: what the instructions do, and that the boxes behind them are right. -/
structure Joint (A : Area) where
  cut : Cut
  eff : Ram → Ram → Prop
  /-- What the RAM must satisfy when a frame gets there. -/
  need : Ram → Prop := fun _ => True
  sound : ∀ {x : Box} {c : Plan.Core}, x.pc = cut.pc → cut.pre x = true → A.Fit x c → need c.p.ram →
    Thru A.spec V c fun c' => (∃ y ∈ cut.after x, A.Fit y c') ∧ eff c.p.ram c'.p.ram ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a

/-- Whatever the cuts do, each finds what it needs. -/
def Needs {A : Area} : Follow → List (Joint A × Follow) → Ram → Prop
  | _, [], _ => True
  | m, j :: js, r => (m.solo = false → Needs m js r) ∧ ∀ a, m.Still r a → j.1.need a ∧ ∀ b, j.1.eff a b → Needs j.2 js b

theorem Needs.after {A : Area} {m : Follow} {r r1 : Ram} (h : m.Still r r1) :
    ∀ {js : List (Joint A × Follow)}, Needs m js r → Needs m js r1
  | [], _ => trivial
  | _ :: _, ⟨n, k⟩ => ⟨fun e => (n e).after h, fun a ha => k a (h.trans ha)⟩

theorem Needs.trivial {A : Area} : ∀ {m : Follow} {js : List (Joint A × Follow)} (_ : ∀ j ∈ js, ∀ r, j.1.need r) (r : Ram), Needs m js r
  | _, [], _, _ => True.intro
  | _, j :: _, h, r => ⟨fun _ => Needs.trivial (fun k hk => h k (List.mem_cons_of_mem _ hk)) r, fun a _ =>
      ⟨h j List.mem_cons_self a, fun b _ => Needs.trivial (fun k hk => h k (List.mem_cons_of_mem _ hk)) b⟩⟩

/-- The cuts and the effects of a list of joints. -/
def cutsOf {A : Area} (js : List (Joint A × Follow)) : List (Cut × Follow) := js.map fun j => (j.1.cut, j.2)
def effsOf {A : Area} (js : List (Joint A × Follow)) : List ((Ram → Ram → Prop) × Follow) := js.map fun j => (j.1.eff, j.2)

theorem Area.part {A : Area} {o : Opts} {ps : Array Proc} {m : Follow} {js : List Cut} {E : List Box} (hl : A.limitsOk = true)
    (hp : A.partOk o ps m js E = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) {c : Plan.Core} {e : Box} (he : e ∈ E)
    (f : A.Fit e c) :
    Thru A.spec V c fun c' => ∃ x, x ∈ ps[ps.size - 1]!.exits ++ ps[ps.size - 1]!.aborts ∧ A.Fit x c' ∧
      (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ m.Still c.p.ram c'.p.ram := by
  obtain ⟨code, off, hold, mm⟩ := f
  simp only [Area.partOk, Area.rootOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hall, hne⟩, hld⟩, ⟨⟨⟨⟨⟨⟨hent, _⟩, ⟨hsv, hlo⟩⟩, _⟩, _⟩, hlt⟩, hge⟩⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_range, List.contains_eq_mem] at hent hsv hlt hge hld
  obtain ⟨e', he', hle⟩ := hent e he
  have E := env hl
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  refine (calls_sound E hall (fun i hi => ProcSpec.summary ext (hld i hi)) _ (by omega) c code off mm.base
    (fun n hn => mm.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  have fin {c' : Plan.Core} {x : Box} (hc : Code Slice.rom c'.p) (ho : c'.ctrl &&& 0x80 = 0)
      (lo : Loose ps[ps.size - 1]!.loose c.p.ram c'.p.ram)
      (hh : Holds ps[ps.size - 1]!.prot A.G c.p.ram x c'.p)
      (hr : ∀ n ∈ ps[ps.size - 1]!.keeps ++ ps[ps.size - 1]!.owns, RelOk A.rels[n]! c'.p.ram) :
      A.Fit x c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ m.Still c.p.ram c'.p.ram :=
    ⟨⟨hc, ho, { hh with frame := fun _ _ => rfl },
      ⟨E.keep _ _ (fun a ha => hh.frame a (hk a ha)) mm.base, hh.glob, fun n hn => hr n (hge n hn)⟩⟩,
      fun a ha => hh.frame a (hsv a (List.mem_append_left _ ha)),
      fun a ha => hh.frame a (hsv a (List.mem_append_right _ ha)), loose_in hlo hh.frame lo⟩
  rintro c' ⟨hc', ho', lo, ⟨x, hx, hh, hr⟩ | ⟨x, hx, hh, hr⟩⟩
  · exact ⟨x, List.mem_append_left _ hx, fin hc' ho' lo hh hr⟩
  · exact ⟨x, List.mem_append_right _ hx, fin hc' ho' lo hh hr⟩

/-- What the rest of `frameOk` gives. -/
structure Area.Side (A : Area) : Prop where
  lim : A.limitsOk = true
  buf : ∃ n, n < A.rels.size ∧ A.rels[n]!.buf = true
  late : ∀ a, a < 0x800 → (gAt A.G a.toUInt16).sub (gAt (lateG A.world A.level A.ev) a.toUInt16) = true
  ctrl : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  size : A.G.size ≤ 0x800

/-- A part that ends anywhere but at a cut ends the frame. -/
theorem Area.part_done {A : Area} {p : Proc} {m : Follow} {js : List Cut} {E : List Box} (H : A.Side) (hp : A.rootOk p m js E = true)
    {es : List ((Ram → Ram → Prop) × Follow)} {x : Box} (hx : x ∈ p.exits ∨ x ∈ p.aborts ∧ (js.map (·.pc)).contains x.pc = false)
    {c : Plan.Core} (h : A.Fit x c) : Thru A.spec V c (A.Done m es c.p.ram) := by
  simp only [Area.rootOk, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨_, hex⟩, _⟩, _⟩, hab⟩, _⟩, _⟩ := hp
  simp only [List.all_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hex hab
  have E := env H.lim
  have hh := h.hold
  have quiet := E.quiet _ h.mem.base hh.glob
  rcases hx with hx | ⟨hx, hcut⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex x hx
    have one {a : UInt16} {u : UInt8} (h : (known A.G x a).sub (.set [u]) = true) : c.p.ram a = u := by
      simpa [VS.mem] using VS.sub_sound h (known_mem hh a)
    exact Thru.here hh.bad quiet (.play ⟨hh.pc.trans h1, h.code, hh.bad, hh.i, h.ctrl, hh.sp.trans h2⟩
      (mem_flags _ (VS.sub_sound h3 hh.p)) h.mem (h4.imp one one) (fun _ _ => rfl) (Trail.still (Follow.Still.refl _ _) _))
  · rcases hab x hx with (h' | h') | ⟨⟨_, hok⟩, h340⟩
    · exact Thru.here hh.bad quiet (.leaves (by simpa [hh.pc] using h'))
    · rw [hcut] at h'; cases h'
    · have g : ∀ a, (gAt (lateG A.world A.level A.ev) a).mem (c.p.ram a) = true := fun a => by
        by_cases ha : a < 0x800
        · have := H.late a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
          rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
          exact VS.sub_sound this (hh.glob a)
        · rw [gAt_out (lateG_facts _ _ _).2.2.1 ha]; rfl
      obtain ⟨n, hn, hb⟩ := H.buf
      have ctrl : c.p.ram 0x778 < 0x80 := by
        have := VS.sub_sound H.ctrl (hh.glob 0x778)
        simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
        obtain ⟨i, hi, e⟩ := this
        rw [← e, UInt8.lt_iff_toNat_lt]
        simp; omega
      have hold : Holds (fun _ => true) (lateG A.world A.level A.ev) c.p.ram x c.p :=
        ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, hh.cells, g, fun _ _ => rfl⟩
      refine (Play.late hok h.code h.ctrl hold ctrl ((h.mem.rel n hn).2 hb)
        (by simpa [VS.mem] using VS.sub_sound h340 (known_mem hh 0x340))).mono ?_
      rintro d ⟨h1, h2, h3, h4⟩
      exact .late h1 h2 h3 h4

/-- A `solo` part that ends at a cut ends at the next one. -/
theorem Area.part_next {A : Area} {p : Proc} {m : Follow} {js : List Cut} {E : List Box} (hp : A.rootOk p m js E = true) {x : Box}
    (hx : x ∈ p.aborts) (hc : (js.map (·.pc)).contains x.pc = true) (h : m.solo = true) : (js.map (·.pc)).head? = some x.pc := by
  simp only [Area.rootOk, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hs⟩, _⟩, _⟩, _⟩ := hp
  simp only [h, Bool.not_true, Bool.false_or, List.all_eq_true, bne_iff_ne, ne_eq] at hs
  cases js with
  | nil => simp at hc
  | cons j js =>
    simp only [List.map_cons, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq, List.mem_map] at hc
    rcases hc with hc | ⟨k, hk, e⟩
    · simp [hc]
    · exact absurd e (hs x hx k (by simpa using hk))

/-- **The parts make up the frame.** -/
theorem Area.chain {A : Area} {hints : String} (H : A.Side)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) :
    ∀ (js : List (Joint A × Follow)) (first : Option UInt8) (m : Follow) (E pend : List Box), A.chainOk hints first m (cutsOf js) E pend = true →
      ∀ {x : Box} {c : Plan.Core} {m0 : Follow}, (x ∈ E ∧ m0 = m ∨ x ∈ pend ∧ (m0.solo = true → ((cutsOf js).map (·.1.pc)).head? = some x.pc)) →
        A.Fit x c → Needs m0 js c.p.ram →
        Thru A.spec V c (A.Done m0 (effsOf js) c.p.ram) := by
  -- one part: the frame ends, or a box waits
  have part1 (cs : List Cut) (es : List ((Ram → Ram → Prop) × Follow)) (first : Option UInt8) (m : Follow) (E pend : List Box)
      (N : Follow → Ram → Prop) (hN : ∀ {m0 : Follow} {r r1 : Ram}, m0.Still r r1 → N m0 r → N m0 r1)
      (hp : (A.partRes hints first m cs E pend).1 = true)
      (R : ∀ {x : Box} {c : Plan.Core} {m0 : Follow}, x ∈ (A.partRes hints first m cs E pend).2 →
        (m0.solo = true → (cs.map (·.pc)).head? = some x.pc) → A.Fit x c → N m0 c.p.ram →
        Thru A.spec V c (A.Done m0 es c.p.ram)) {x : Box} {c : Plan.Core} {m0 : Follow}
      (hx : x ∈ E ∧ m0 = m ∨ x ∈ pend ∧ (m0.solo = true → (cs.map (·.pc)).head? = some x.pc))
      (f : A.Fit x c) (n : N m0 c.p.ram) : Thru A.spec V c (A.Done m0 es c.p.ram) := by
    unfold Area.partRes at hp R
    by_cases hE : E.isEmpty = true
    · rw [List.isEmpty_iff.1 hE] at hx
      simp only [hE, if_true] at R
      have hx := hx.resolve_left fun h => absurd h.1 List.not_mem_nil
      exact R hx.1 hx.2 f n
    · simp only [hE, if_false, Bool.false_eq_true] at hp R
      rcases hx with ⟨hx, rfl⟩ | hx
      · generalize A.solvedPart hints first m0 cs E = sol at hp R
        have r2 : A.rootOk sol.2[sol.2.size - 1]! m0 cs E = true := by
          simp only [Area.partOk, Bool.and_eq_true] at hp; exact hp.2
        refine (Area.part H.lim hp ext hx f).bind ?_
        rintro c1 ⟨y, hy, g, sv, same⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact (Area.part_done H r2 (.inl hy) g).mono fun _ d => d.after sv same
        by_cases hc : (cs.map (·.pc)).contains y.pc = true
        · exact (R (List.mem_append_right _ (List.mem_filter.2 ⟨hy, hc⟩)) (Area.part_next r2 hy hc) g (hN same n)).mono fun _ d => d.after sv same
        · exact (Area.part_done H r2 (.inr ⟨hy, by simpa using hc⟩) g).mono fun _ d => d.after sv same
      · exact R (List.mem_append_left _ hx.1) hx.2 f n
  intro js
  induction js with
  | nil =>
    intro first m E pend h x c m0 hx f n
    simp only [cutsOf, List.map_nil, Area.chainOk, Bool.and_eq_true] at h
    refine part1 [] [] first m E pend (fun _ _ => True) (fun _ _ => trivial) h.1 (fun {x c m0} hx _ f _ => ?_) hx f trivial
    unfold Area.partRes at hx
    split at hx
    · rw [List.isEmpty_iff.1 h.2] at hx; exact absurd hx List.not_mem_nil
    · rw [List.isEmpty_iff.1 h.2] at hx; simp at hx
  | cons j js ih =>
    intro first m E pend h x c m0 hx f n
    simp only [cutsOf, List.map_cons, List.map_map, Area.chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have R : ∀ (x : Box) (c : Plan.Core) (m0 : Follow),
        x ∈ (A.partRes hints first m (j.1.cut :: js.map ((fun x => x.1) ∘ fun j => (j.1.cut, j.2))) E pend).2 →
          (m0.solo = true → some j.1.cut.pc = some x.pc) → A.Fit x c → Needs m0 (j :: js) c.p.ram → Thru A.spec V c (A.Done m0 ((j.1.eff, j.2) :: effsOf js) c.p.ram) := by
      clear hx f n x c m0
      intro x c m0 hx hs f n
      by_cases e : x.pc = j.1.cut.pc
      · have hn : x ∈ (A.partRes hints first m (j.1.cut :: js.map ((fun x => x.1) ∘ fun j => (j.1.cut, j.2))) E pend).2.filter
            (·.pc == j.1.cut.pc) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 e⟩
        refine (j.1.sound e (List.all_eq_true.1 h2 x hn) f (n.2 _ (Follow.Still.refl _ _)).1).bind ?_
        rintro c1 ⟨⟨y, hy, g⟩, eff, same⟩
        have hm := List.mem_flatMap.2 ⟨x, hn, hy⟩
        refine (ih _ _ _ _ h3 (.inl ⟨hm, rfl⟩) g ((n.2 _ (Follow.Still.refl _ _)).2 _ eff)).mono fun c2 d => ?_
        cases d with
        | play a b d e s t => exact .play a b d e (fun i hi => (s i hi).trans (same i hi)) (.inr ⟨_, _, Follow.Still.refl _ _, eff, t⟩)
        | late a b d s => exact .late a b d fun i hi => (s i hi).trans (same i hi)
        | leaves h => exact .leaves h
      · have ns : m0.solo = false := Bool.eq_false_iff.2 fun h => e (Option.some.inj (hs h)).symm
        refine (ih _ _ _ _ h3 (.inr ⟨List.mem_filter.2 ⟨hx, by simpa using e⟩, fun h => by rw [ns] at h; cases h⟩) f (n.1 ns)).mono fun c2 d => ?_
        cases d with
        | play a b d e s t => exact .play a b d e s (.inl (by rw [ns]; exact t))
        | late a b d s => exact .late a b d s
        | leaves h => exact .leaves h
    exact part1 _ ((j.1.eff, j.2) :: effsOf js) first m E pend (fun m0 => Needs m0 (j :: js)) (fun h => Needs.after h) h1
      (fun {x c m0} hx hs => R x c m0 hx fun h => by simpa using hs h) (hx.imp id fun h => ⟨h.1, fun k => by simpa [cutsOf] using h.2 k⟩) f n

/-- **A gameplay frame**, from the sound engine to the end of the interrupt handler: sound, pause, controllers, timers
and the whole game engine, for every state that fits the area's memory condition and in which `st` holds. `trail` says how
the cells of the modes change. -/
theorem Area.frame {A : Area} {hints : String} {st : Cells} {m : Follow} {js : List (Joint A × Follow)}
    (hp : A.frameOk hints st m (cutsOf js) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!)
    {c : Plan.Core} (h : At 0x80E4 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0) (h3 : c.p.ram 0x773 = 0) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (mm : A.Mem c.p.ram)
    (n : Needs m js c.p.ram) :
    Thru A.spec V c (A.Done m (effsOf js) c.p.ram) := by
  simp only [Area.frameOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨hl, hch⟩, hbuf⟩, hlate⟩, h778⟩, hsize⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at hbuf hlate
  obtain ⟨hpc, hc, hbad, hi, ho, hs⟩ := h
  refine Area.chain ⟨hl, hbuf, hlate, h778, hsize⟩ ext js none m _ _ hch (x := startBox st) (.inl ⟨by simp, rfl⟩) ⟨hc, ho, ?_, mm⟩ n
  refine ⟨hpc, hs, rfl, rfl, rfl, flags_mem _ hf, hi, hbad, fun d hd => ?_, mm.glob, fun _ _ => rfl⟩
  simp only [startBox, List.cons_append, List.nil_append, List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · simp [VS.mem, h2]
  · simp [VS.mem, h3]
  · exact hst d hd

#print axioms Area.frame
end Smb.Level.Play

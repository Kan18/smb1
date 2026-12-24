import Smb.Level.Play.Stages

/-!
# One off the game timer

`digitsJoint`: the instructions `ldy #$23; lda #$ff; sta $139; jsr $8F5F`, which take one off the three digits
`$7F8`-`$7FA`. They stand at two places, in `RunGameTimer` (`$B78B` to `$B795`) and in `AwardGameTimerPoints` (`$D327` to
`$D331`); the joint has the place and the stack pointer as arguments. That the count goes down by exactly one is read off
999 small tables, one for each count. `forkJoint` splits a box into cases and does nothing else. Nothing here is about one
level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-! ## A stretch with a table for each case -/

/-- `Area.stretchOk` for one case: it starts with the cells `pre`, and ends with the cells `post`. -/
def Area.caseOk (A : Area) (o : Opts) (f : Cfg) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (q : Cells × Cells) : Bool :=
  let e : Box := { extEntry pc s with cells := q.1 }
  let ps := build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s []
  allOk (stepM (end_ :: V) A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) &&
     q.2.all fun c => (known A.G b c.1).sub c.2) &&
   p.aborts.isEmpty && (List.range 0x800).all (fun a => inRanges w a.toUInt16 || p.prot a.toUInt16) &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

def Area.casesOk (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (cases : List (Cells × Cells)) : Bool :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  A.limitsOk && cases.all (A.caseOk o f pc end_ s w)

theorem Area.cases {A : Area} {hints : String} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {cases : List (Cells × Cells)}
    (hp : A.casesOk hints pc end_ s w cases = true) {q : Cells × Cells} (hq : q ∈ cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hpre : ∀ d ∈ q.1, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec V c fun c' => A.Across end_ s w c.p.ram c' ∧ ∀ d ∈ q.2, d.2.mem (c'.p.ram d.1) = true := by
  simp only [Area.casesOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 hp q hq
  simp only [Area.caseOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with cells := q.1 } c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine ((calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, hr⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex x hx
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      fun d hd => VS.sub_sound (h4 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hx; exact absurd hx List.not_mem_nil

/-- The box behind a stretch: the facts `new`, and what the box before it says of cells the stretch does not write. -/
def pastBox (x : Box) (end_ : UInt16) (w : List (UInt16 × UInt16)) (new : Cells) : Box := { x with
  pc := end_, a := .top, x := .top, y := .top, p := .set flags,
  cells := new.foldl (fun l d => Cells.set l d.1 d.2) (x.cells.filter fun c => !inRanges w c.1) }

theorem mem_sets {d : UInt16 × VS} : ∀ {new l : Cells}, d ∈ new.foldl (fun l d => Cells.set l d.1 d.2) l → d ∈ new ∨ d ∈ l
  | [], _, h => .inr h
  | e :: new, l, h => by
    rcases mem_sets (new := new) (l := Cells.set l e.1 e.2) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases mem_set h with rfl | h
      · exact .inl List.mem_cons_self
      · exact .inr h

theorem past_fit {A : Area} {x : Box} {c c' : Plan.Core} {end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {new : Cells}
    (f : A.Fit x c) (hs : x.s = s) (hlow : low x = true) (q : A.Across end_ s w c.p.ram c')
    (hn : ∀ d ∈ new, d.2.mem (c'.p.ram d.1) = true) : A.Fit (pastBox x end_ w new) c' := by
  refine ⟨q.here.code, q.here.nmiOff, ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_,
    q.mem.glob, fun _ _ => rfl⟩, q.mem⟩
  intro d hd
  rcases mem_sets hd with hd | hd
  · exact hn d hd
  obtain ⟨hd, hw⟩ := List.mem_filter.1 hd
  rw [q.same _ (by simpa using List.all_eq_true.1 hlow d hd) (by simpa using hw)]; exact f.hold.cells d hd

/-! ## Cases -/

/-- At `pc` nothing happens, but the box is split into the cases `cases`, of which one holds. -/
def forkCut (pc : UInt16) (cases : List Cells) : Cut where
  pc := pc
  pre b := low b
  after b := cases.map fun l => { b with cells := l.foldl (fun l d => Cells.set l d.1 d.2) b.cells }

def forkJoint (A : Area) (hl : A.limitsOk = true) (pc : UInt16) (cases : List Cells)
    (cover : ∀ r, A.Mem r → ∃ l ∈ cases, ∀ d ∈ l, d.2.mem (r d.1) = true) : Joint A where
  cut := forkCut pc cases
  eff r r' := r' = r
  sound := fun {x c} _ _ f _ => by
    obtain ⟨l, hm, h⟩ := cover _ f.mem
    refine Thru.here f.hold.bad (f.mem.quiet hl) ⟨⟨_, List.mem_map.2 ⟨l, hm, rfl⟩, f.code, f.ctrl, { f.hold with cells := fun d hd => ?_ }, f.mem⟩,
      rfl, fun _ _ => rfl⟩
    exact (mem_sets hd).elim (h d) (f.hold.cells d)

/-! ## The digits -/

/-- What is left on the game timer. -/
def count (r : Ram) : Nat := 100 * (r 0x7F8).toNat + 10 * (r 0x7F9).toNat + (r 0x7FA).toNat

/-- Its digits are digits. -/
structure Decimal (r : Ram) : Prop where
  hundreds : r 0x7F8 ≤ 9
  tens : r 0x7F9 ≤ 9
  ones : r 0x7FA ≤ 9

/-- The amounts to add to the five digits before the last are 0 (`DigitModifier`). -/
def addends : List UInt16 := [0x134, 0x135, 0x136, 0x137, 0x138]
def Clear (r : Ram) : Prop := ∀ a ∈ addends, r a = 0

/-- What the stretch writes, besides the return address: the amounts, and the six digits from `$7F5`. -/
def digitRanges : List (UInt16 × UInt16) := [(0x133, 0x139), (0x7F5, 0x7FA)]
def digitWrites (s : UInt8) : List (UInt16 × UInt16) := digitRanges ++ [(0x100 + s.toUInt16 - 3, 0x100 + s.toUInt16)]

/-- One is taken off. -/
structure Less (s : UInt8) (r r' : Ram) : Prop where
  before : Decimal r
  after : Decimal r'
  one : count r = count r' + 1
  clear : Clear r'
  last : r' 0x139 = 0
  same : ∀ a, a < 0x800 → inRanges (digitWrites s) a = false → r' a = r a

def digitSets (a b c : VS) : Cells := [(0x7F8, a), (0x7F9, b), (0x7FA, c)]
def digitsOf (n : Nat) : Cells := digitSets (.set [(n / 100).toUInt8]) (.set [(n / 10 % 10).toUInt8]) (.set [(n % 10).toUInt8])
def zeros (l : List UInt16) : Cells := l.map fun a => (a, .set [0])
def digitCases : List (Cells × Cells) :=
  (List.range 999).map fun n => (zeros addends ++ digitsOf (n + 1), zeros (addends ++ [0x139]) ++ digitsOf n)

def Area.digitsOk (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) : Bool := A.casesOk hints pc end_ s (digitWrites s) digitCases

/-- The hints for these tables: the cells to follow. -/
def callHints : String := "entry 8000 FF\nnes\nfast\np 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7\npin 133 139\ntrack 133 139\ntrack 7f5 7fa\n"

def tenSet : VS := .set ((List.range 10).map Nat.toUInt8)

theorem ten_mem {u : UInt8} : tenSet.mem u = true ↔ u ≤ 9 := by
  rw [tenSet, small_mem (by decide), UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl]; omega

def digitsCut (g : Global) (pc end_ : UInt16) (s : UInt8) (clear : Bool) : Cut where
  pc := pc
  pre b := b.s == s && b.p.sub (.set flags) && low b && (clear || addends.all fun a => (known g b a).sub (.set [0])) &&
    ([0x7F8, 0x7F9, 0x7FA].all fun a => (known g b a).sub tenSet) && [0x7F8, 0x7F9, 0x7FA].any fun a => !(known g b a).mem 0
  after b := [pastBox b end_ (digitWrites s) (zeros (addends ++ [0x139]) ++ digitSets tenSet tenSet tenSet)]

theorem digitsOf_iff {n : Nat} (hn : n < 1000) {r : Ram} : (∀ d ∈ digitsOf n, d.2.mem (r d.1) = true) ↔ Decimal r ∧ count r = n := by
  simp only [digitsOf, digitSets, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, VS.mem, List.contains_eq_mem,
    List.mem_singleton, decide_eq_true_eq]
  have v {k : Nat} (h : k < 256) (u : UInt8) : u = k.toUInt8 ↔ u.toNat = k := by
    rw [← UInt8.toNat_inj, show k.toUInt8.toNat = k % 256 from UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]
  rw [v (by omega), v (by omega), v (by omega)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_⟩, by unfold count; omega⟩ <;> rw [UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl] <;> omega
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    rw [UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl] at h1 h2 h3
    unfold count at h
    omega

/-- **One off the game timer.** `clear` says that the area's condition itself has the amounts at 0; else the box must. -/
def digitsJoint (A : Area) {hints : String} {pc end_ : UInt16} {s : UInt8} (hp : A.digitsOk hints pc end_ s = true)
    (hs : 0x20 ≤ s ∧ s ≤ 0xFC) (clear : Bool) (hc : clear = true → ∀ r, A.Mem r → Clear r) : Joint A where
  cut := digitsCut A.G pc end_ s clear
  eff := Less s
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [digitsCut, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, a, ha, h6⟩ := hpre
    have dec : Decimal c.p.ram := by
      have k {a} (ha : a ∈ [0x7F8, 0x7F9, 0x7FA]) := ten_mem.1 (VS.sub_sound (h5 a ha) (known_mem hh a))
      exact ⟨k (by simp), k (by simp), k (by simp)⟩
    have cl : Clear c.p.ram := h4.elim (fun e => hc e _ f.mem) fun h a ha => by
      simpa [VS.mem] using VS.sub_sound (h a ha) (known_mem hh a)
    have pos : count c.p.ram ≠ 0 := fun e => by
      have z : c.p.ram a = 0 := by
        unfold count at e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        apply UInt8.toNat_inj.1
        rcases ha with rfl | rfl | rfl <;> simp only [UInt8.toNat_zero] <;> omega
      have := known_mem hh a
      rw [z, h6] at this; cases this
    have big : count c.p.ram < 1000 := by
      obtain ⟨d1, d2, d3⟩ := dec
      rw [UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl] at d1 d2 d3
      unfold count; omega
    obtain ⟨n, hn⟩ : ∃ n, count c.p.ram = n + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero pos).symm⟩
    refine (Area.cases hp (List.mem_map.2 ⟨n, List.mem_range.2 (by omega), rfl⟩)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p)) (fun d hd => ?_) f.mem).mono ?_
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
        simp [VS.mem, cl a ha]
      · exact (digitsOf_iff (by omega)).2 ⟨dec, hn⟩ d hd
    · rintro c' ⟨q, post⟩
      obtain ⟨dec', hn'⟩ := (digitsOf_iff (n := n) (by omega)).1 fun d hd => post d (List.mem_append_right _ hd)
      have z {a : UInt16} (ha : a ∈ addends ++ [0x139]) : c'.p.ram a = 0 := by
        simpa [VS.mem] using post _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))
      refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => ?_⟩,
        ⟨dec, dec', by omega, fun a ha => z (List.mem_append_left _ ha), z (by simp), q.same⟩, fun a ha => q.same a (by revert a; decide) ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · exact post d (List.mem_append_left _ hd)
        · simp only [digitSets, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · exact ten_mem.2 dec'.hundreds
          · exact ten_mem.2 dec'.tens
          · exact ten_mem.2 dec'.ones
      · have top : ∀ a ∈ saved, 0x1FD ≤ a ∧ a ≤ 0x1FF := by decide
        have ha := top a ha
        obtain ⟨g1, g2⟩ := hs
        clear hp f hh h1 h2 h3 h4 h5 h6 dec cl pos big hn q post dec' hn' z
        simp only [digitWrites, digitRanges, inRanges, List.cons_append, List.nil_append, List.any_cons, List.any_nil, Bool.or_false]
        bv_decide

#print axioms digitsJoint
end Smb.Level.Play

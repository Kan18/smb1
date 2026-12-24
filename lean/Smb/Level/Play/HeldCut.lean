import Smb.Level.Play.Across

/-!
# A cut around a routine, with A known in front

A case (`HCase`) says what A and some cells are in front, which cells the stretch leaves alone (`held`), and lists of facts of which one holds behind (`posts`). `heldJoint` makes a cut of some cases: `want` is
what the solver's box must know in front, `facts` what the frame must know there, `keep` the cells whose facts go through, `news` what holds behind in every case. `Took` is what a frame learns from passing it. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

structure HCase where
  a : VS
  held : List UInt16
  pre : Cells
  posts : List Cells

def Area.heldPieces (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) (q : HCase) : Opts × Array Proc :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  let e : Box := { extEntry pc s with a := q.a, cells := q.pre }
  (o, build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s [])

def Area.heldFits (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) (q : HCase) : Bool :=
  let e : Box := { extEntry pc s with a := q.a, cells := q.pre }
  let r := A.heldPieces hints pc end_ s q
  allOk (stepM (end_ :: V) A.G) A.rels [] r.1.forks A.G K r.2 && r.2.size != 0 &&
  (let p := r.2[r.2.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) &&
     q.posts.any fun l => l.all fun c => (known A.G b c.1).sub c.2) &&
   p.aborts.isEmpty && q.held.all p.prot &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

/-- Checked by running it: every case. -/
def Area.heldOk (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) (cs : List HCase) : Bool := A.limitsOk && cs.all (A.heldFits hints pc end_ s)

/-- What the stretch says: one of the cases. -/
def Took (cs : List HCase) (r r' : Ram) : Prop :=
  ∃ q ∈ cs, (∀ d ∈ q.pre, d.2.mem (r d.1) = true) ∧ (∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (r' d.1) = true) ∧ ∀ a ∈ q.held, r' a = r a

theorem Area.take {A : Area} {hints : String} {pc end_ : UInt16} {s : UInt8} {cs : List HCase} (hp : A.heldOk hints pc end_ s cs = true) {q : HCase} (hq : q ∈ cs) {c : Plan.Core}
    (h : At pc s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (ha : q.a.mem c.p.regs.a = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec V c fun c' => At end_ s c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ A.Mem c'.p.ram ∧ (∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (c'.p.ram d.1) = true) ∧ ∀ a ∈ q.held, c'.p.ram a = c.p.ram a := by
  simp only [Area.heldOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 hp q hq
  simp only [Area.heldFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize A.heldPieces hints pc end_ s q = r at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.contains_eq_mem, List.mem_range] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (r.2.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with a := q.a, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, ha, rfl, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine ((calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, l, hl', h5⟩ := hex y hy
    exact ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩,
      ⟨l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩, fun a ha => hh.frame a (hsv a ha)⟩
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

def heldBox (b : Box) (end_ : UInt16) (keep : List UInt16) (news : Cells) : Box :=
  { extEntry end_ b.s with cells := news.foldl (fun l d => Cells.set l d.1 d.2) (b.cells.filter fun c => keep.contains c.1) }
def heldCut (g : Global) (pc end_ : UInt16) (s root : UInt8) (want : List (VS × Cells)) (keep : List UInt16) (news : Cells) : Cut where
  pc := pc
  pre b := b.s == s && b.p.sub (.set flags) && want.any fun w => b.a.sub w.1 && w.2.all fun d => (known g b d.1).sub d.2
  after b := [heldBox b end_ keep news]
  root := root

/-- `keep` is held in every case, and `news` is in every end. -/
def heldCommon (cs : List HCase) (keep : List UInt16) (news : Cells) : Bool :=
  saved.all keep.contains && cs.all fun q => keep.all q.held.contains && q.posts.all fun l => news.all fun d => l.any fun e => e.1 == d.1 && e.2.sub d.2

def heldJoint (A : Area) {hints : String} {pc end_ : UInt16} {s : UInt8} {cs : List HCase} (hp : A.heldOk hints pc end_ s cs = true) (root : UInt8) (want : List (VS × Cells))
    (facts : Cells) (keep : List UInt16) (news : Cells) (hc : heldCommon cs keep news = true)
    (cover : ∀ r, A.Mem r → (∀ d ∈ facts, d.2.mem (r d.1) = true) → ∀ w ∈ want, ∀ a, w.1.mem a = true → (∀ d ∈ w.2, d.2.mem (r d.1) = true) → ∃ q ∈ cs, q.a.mem a = true ∧ ∀ d ∈ q.pre, d.2.mem (r d.1) = true) : Joint A where
  cut := heldCut A.G pc end_ s root want keep news
  eff := Took cs
  need r := ∀ d ∈ facts, d.2.mem (r d.1) = true
  sound := by
    intro b c hpc hpre f known
    have hh := f.hold
    simp only [heldCut, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at hpre
    obtain ⟨⟨h1, h2⟩, w, hw, h3, h4⟩ := hpre
    simp only [heldCommon, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hc
    obtain ⟨sv, hc⟩ := hc
    obtain ⟨q, hq, ha, hpre⟩ := cover _ f.mem known w hw _ (VS.sub_sound h3 hh.a) fun d hd => VS.sub_sound (h4 d hd) (known_mem hh d.1)
    refine (Area.take hp hq ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p)) ha hpre f.mem).mono ?_
    rintro c' ⟨a, fl, m, ⟨l, hl, post⟩, same⟩
    have kp : ∀ i ∈ keep, c'.p.ram i = c.p.ram i := fun i hi => same i ((hc q hq).1 i hi)
    refine ⟨⟨_, List.mem_singleton.2 rfl, a.code, a.nmiOff, ⟨a.pc, a.sp.trans h1.symm, rfl, rfl, rfl, flags_mem _ fl, a.i, a.bad, fun d hd => ?_, m.glob, fun _ _ => rfl⟩, m⟩,
      ⟨q, hq, hpre, ⟨l, hl, post⟩, same⟩, fun i hi => kp i (sv i hi)⟩
    rcases mem_sets hd with hd | hd
    · obtain ⟨e, he, e1, e2⟩ := (hc q hq).2 l hl d hd
      rw [← e1]; exact VS.sub_sound e2 (post e he)
    · obtain ⟨hd, k⟩ := List.mem_filter.1 hd
      rw [kp _ (by simpa using k)]; exact hh.cells d hd

#print axioms heldJoint
end Smb.Level.Play

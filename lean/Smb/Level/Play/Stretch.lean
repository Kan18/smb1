import Smb.Level.Play.Digits

/-!
# A cut whose effect is read off small tables

`stretchJoint`: the instructions from `pc` to `end_`, run by the solver once for each case. A case has facts about cells
before (`pre`) and, for its ends, lists of facts of which one holds behind (`posts`); the cases come in families, each with
the cells it may write. `Did` is what a frame learns from passing the cut. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What a case says before the stretch, and the alternatives behind it. -/
structure Case where
  pre : Cells
  posts : List Cells

/-- Some cases, with the cells that may be written in them. -/
structure Family where
  writes : List (UInt16 × UInt16)
  cases : List Case

def Area.caseFits (A : Area) (o : Opts) (f : Cfg) (x : VS) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (q : Case) : Bool :=
  let e : Box := { extEntry pc s with x := x, cells := q.pre }
  let ps := build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s []
  allOk (stepM (end_ :: V) A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) && b.x.sub x &&
     q.posts.any fun l => l.all fun c => (known A.G b c.1).sub c.2) &&
   p.aborts.isEmpty && (List.range 0x800).all (fun a => inRanges w a.toUInt16 || p.prot a.toUInt16) &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

/-- Checked by running it: every case of every family. `x` is what is known of X at both ends. -/
def Area.familiesOk (A : Area) (hints : String) (x : VS) (pc end_ : UInt16) (s : UInt8) (fam : List Family) : Bool :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  A.limitsOk && fam.all fun F => F.cases.all (A.caseFits o f x pc end_ s F.writes)

/-- What passing the stretch says: one of the cases. -/
def Did (fam : List Family) (r r' : Ram) : Prop :=
  ∃ F ∈ fam, ∃ q ∈ F.cases, (∀ d ∈ q.pre, d.2.mem (r d.1) = true) ∧ (∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (r' d.1) = true) ∧
    ∀ a, a < 0x800 → inRanges F.writes a = false → r' a = r a

theorem Area.did {A : Area} {hints : String} {x : VS} {pc end_ : UInt16} {s : UInt8} {fam : List Family}
    (hp : A.familiesOk hints x pc end_ s fam = true) {F : Family} (hF : F ∈ fam) {q : Case} (hq : q ∈ F.cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec V c fun c' => A.Across end_ s F.writes c.p.ram c' ∧ x.mem c'.p.regs.x = true ∧
      ∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (c'.p.ram d.1) = true := by
  simp only [Area.familiesOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hp F hF) q hq
  simp only [Area.caseFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine ((calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l, hl', h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      VS.sub_sound h4 hh.x, l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

/-- The cut: `req` is what the box in front must know, `w` the cells forgotten, and `news` the alternatives behind. -/
def stretchCut (g : Global) (x : VS) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (req : Cells) (news : List Cells) : Cut where
  pc := pc
  pre b := b.s == s && b.p.sub (.set flags) && low b && b.x.sub x && req.all fun d => (known g b d.1).sub d.2
  after b := news.map fun n => { pastBox b end_ w n with x := x }

/-- `w` covers what the families write, and `news` what they say behind. -/
def familiesFit (fam : List Family) (w : List (UInt16 × UInt16)) (news : List Cells) : Bool :=
  fam.all fun F => (List.range 0x800).all (fun a => !inRanges F.writes a.toUInt16 || inRanges w a.toUInt16) &&
    F.cases.all fun q => q.posts.all fun l => news.any fun n => n.all fun d => l.any fun e => e.1 == d.1 && e.2.sub d.2

def stretchJoint (A : Area) {hints : String} {x : VS} {pc end_ : UInt16} {s : UInt8} {fam : List Family}
    (hp : A.familiesOk hints x pc end_ s fam = true) (w : List (UInt16 × UInt16)) (req : Cells) (news : List Cells)
    (hf : familiesFit fam w news = true) (hw : saved.all (fun a => !inRanges w a) = true) (need : Ram → Prop)
    (cover : ∀ r, A.Mem r → need r → (∀ d ∈ req, d.2.mem (r d.1) = true) → ∃ F ∈ fam, ∃ q ∈ F.cases, ∀ d ∈ q.pre, d.2.mem (r d.1) = true) :
    Joint A where
  cut := stretchCut A.G x pc end_ s w req news
  eff := Did fam
  need := need
  sound := by
    intro b c hpc hpre f n
    have hh := f.hold
    simp only [stretchCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpre
    obtain ⟨F, hF, q, hq, hq'⟩ := cover _ f.mem n fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)
    simp only [familiesFit, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.mem_range] at hf hw
    have sub {a : UInt16} (ha : a < 0x800) (h : inRanges w a = false) : inRanges F.writes a = false := by
      have := (hf F hF).1 a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h] at this
      exact this.resolve_right (by decide)
    refine (Area.did hp hF hq ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (VS.sub_sound h4 hh.x) hq' f.mem).mono ?_
    rintro c' ⟨a, hx, l, hl, post⟩
    obtain ⟨n, hn, hnl⟩ := (hf F hF).2 q hq l hl
    have a' : A.Across end_ s w c.p.ram c' := ⟨a.here, a.flags, a.mem, fun i hi h => a.same i hi (sub hi h)⟩
    have g := past_fit f h1 h3 a' (new := n) fun d hd => by
      obtain ⟨e, he, e1, e2⟩ := hnl d hd
      rw [← e1]; exact VS.sub_sound e2 (post e he)
    refine ⟨⟨_, List.mem_map.2 ⟨n, hn, rfl⟩, ⟨g.code, g.ctrl, { g.hold with x := hx }, g.mem⟩⟩,
      ⟨F, hF, q, hq, hq', ⟨l, hl, post⟩, a.same⟩, fun i hi => a'.same i (by revert i; decide) (hw i hi)⟩

#print axioms stretchJoint
end Smb.Level.Play

import Smb.Level.Play.Across

/-!
# A stretch in one of many cases, with cells that may only get certain values

Like `Area.cross`, but a case also says which cells are `held`, and of the cells in `loose` that they are as before or have one of the values given. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

structure LCase where
  held : List UInt16
  loose : Cells
  pre : Cells
  posts : List Cells

/-- The pieces of the stretch. -/
def Area.loosePieces (A : Area) (hints : String) (x : VS) (pc end_ : UInt16) (s : UInt8) (q : LCase) : Opts × Array Proc :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := q.loose }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  let e : Box := { extEntry pc s with x := x, cells := q.pre }
  (o, build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s [])

def Area.looseFits (A : Area) (hints : String) (x x' : VS) (pc end_ : UInt16) (s : UInt8) (q : LCase) : Bool :=
  let e : Box := { extEntry pc s with x := x, cells := q.pre }
  let r := A.loosePieces hints x pc end_ s q
  allOk (stepM (end_ :: V) A.G) A.rels [] r.1.forks A.G K r.2 && r.2.size != 0 &&
  (let p := r.2[r.2.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) && b.x.sub x' &&
     q.posts.any fun l => l.all fun c => (known A.G b c.1).sub c.2) &&
   p.aborts.isEmpty && q.held.all p.prot && p.gives q.loose &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

/-- Checked by running it: every case. `x` is what is known of X in front, `x'` behind. -/
def Area.looseOk (A : Area) (hints : String) (x x' : VS) (pc end_ : UInt16) (s : UInt8) (cases : List LCase) : Bool :=
  A.limitsOk && cases.all (A.looseFits hints x x' pc end_ s)

/-- What such a stretch says. -/
structure Area.Went (A : Area) (end_ : UInt16) (s : UInt8) (x' : VS) (q : LCase) (r : Ram) (c : Plan.Core) : Prop where
  here : At end_ s c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem c.p.ram
  x : x'.mem c.p.regs.x = true
  still : ({ held := q.held, loose := q.loose } : Follow).Still r c.p.ram
  post : ∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (c.p.ram d.1) = true

theorem Area.went {A : Area} {hints : String} {x x' : VS} {pc end_ : UInt16} {s : UInt8} {cases : List LCase}
    (hp : A.looseOk hints x x' pc end_ s cases = true) {q : LCase} (hq : q ∈ cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec V c (A.Went end_ s x' q c.p.ram) := by
  simp only [Area.looseOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 hp _ hq
  simp only [Area.looseFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize A.loosePieces _ _ _ _ _ _ = R at hp
  obtain ⟨o, ps⟩ := R
  simp only at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlo⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine ((calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨hc', ho', lo, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l, hl', h5⟩ := hex y hy
    exact ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n (List.mem_range.2 hn))⟩, VS.sub_sound h4 hh.x,
      ⟨fun a ha => hh.frame a (hsv a ha), loose_in hlo hh.frame lo⟩, l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

#print axioms Area.went
end Smb.Level.Play

import Smb.Level.Play.Stretch
import Smb.Level.Surface.LateStep

/-!
# A stretch read off small tables that avoids more than its own end

`Area.passOk` is `Area.familiesOk` for one family, with addresses `W` that the stretch must not come to before its end. So two such stretches, one behind the other, make one that avoids the end of the
second (by `Thru.bind`), and what is known of it can be joined with another theorem about the same run (`Thru.both`). Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Surface

def Area.passOk (A : Area) (W : List UInt16) (hints : String) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (cs : List Case) : Bool :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  A.limitsOk && cs.all fun q =>
    let e : Box := { extEntry pc s with cells := q.pre }
    let ps := build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s []
    allOk (stepM (end_ :: (W ++ V)) A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
    (let p := ps[ps.size - 1]!
     p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) &&
       q.posts.any fun l => l.all fun c => (known A.G b c.1).sub c.2) &&
     p.aborts.isEmpty && (List.range 0x800).all (fun a => inRanges w a.toUInt16 || p.prot a.toUInt16) &&
     (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

theorem Area.pass {A : Area} {W : List UInt16} {hints : String} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {cs : List Case}
    (hp : A.passOk W hints pc end_ s w cs = true) {q : Case} (hq : q ∈ cs) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hpre : Has q.pre c.p.ram) (m : A.Mem c.p.ram) :
    Thru A.spec (end_ :: (W ++ V)) c fun c' => A.Across end_ s w c.p.ram c' ∧ ∃ l ∈ q.posts, Has l c'.p.ram := by
  simp only [Area.passOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 hp q hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, l, hl', h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil


#print axioms Area.pass
end Smb.Level.Play

import Smb.Bound.SweepReach
import Smb.Bound.SweepAreaLink

/-!
# The sound engine as a piece of a handler run

From `$80E4` to `$80E7`, checked with the box solver of the gameplay proofs under an area's condition. It writes only
`soundCells`, and leaves them as the area says.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Sum Smb.Sim

/-- The area with other values for `$0E` and any for `$765`, with the pipe event, and without its loader, which the sound
engine does not call. -/
def muted (A : Area) (e : List UInt8) : Area := { A with G := paint A.G [(0x0E, .set e), (0x765, .top)], ext := #[], ev := [3] }

def soundCut : Smb.Sum.Cut := { pc := 0x80E7, pre := fun _ => true, after := fun _ => [], root := 0xFC }

def deaf : List UInt16 := ((List.range 0x800).map Nat.toUInt16).filter fun a => !soundCells.contains a

/-- Some relation of the area keeps `$7C7` below 50. -/
def soundTie (A : Area) : Bool := (List.range A.rels.size).any fun n =>
  A.rels[n]!.rows.all fun r => r.any fun c => c.1 == 0x7C7 && c.2.sub (below 50)

theorem deaf_mem {a : UInt16} (ha : a < 0x800) (hn : a ∉ soundCells) : a ∈ deaf := by
  unfold deaf
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨a.toNat, List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha), UInt16.ofNat_toNat⟩, ?_⟩
  rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hn

def hearOk (A : Area) (hints : String) : Bool :=
  let m : Follow := { held := deaf }
  let (o, ps) := A.solvedPart hints none m [soundCut] [startBox []]
  A.limitsOk && A.partOk o ps m [soundCut] [startBox []] && A.world == 0 && A.level == 0 && soundTie A &&
    (ps[ps.size - 1]!.exits ++ ps[ps.size - 1]!.aborts).all fun b => b.pc == 0x80E7 && b.s == 0xFC && b.p.sub plainP

theorem spec_pipe {A : Area} (hw : A.world = 0) (hl : A.level = 0) (he : A.ev = [3]) : A.spec = pipeSpec := by
  cases A
  simp only at hw hl he
  subst hw hl he
  unfold Area.spec pipeSpec
  congr 1
  funext r
  have e : ([3] : List UInt8).contains (r 0x0E) = (r 0x0E == 3) := by simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  simp only [Area.evOut, Smb.Plan.leftRam, pipeRam, e]

theorem plainP_mem (p : UInt8) : plainP.mem p = true ↔ p &&& 0x3C = 0x24 := by
  have all : p ∈ allBytes := List.mem_map.mpr ⟨p.toNat, List.mem_range.mpr p.toNat_lt, UInt8.ofNat_toNat⟩
  simp [plainP, VS.mem, all]

theorem plain_regP {p : UInt8} (h : p &&& 0x3C = 0x24) : regP.mem p = true := by
  rw [flags]; unfold Slice.POk; revert h; bv_decide

theorem muted_mem {A : Area} {e : List UInt8} {r : Ram} (m : A.Mem r) (h : (VS.set e).mem (r 0x0E) = true) : (muted A e).Mem r := by
  refine ⟨m.base, fun a => ?_, m.rel⟩
  refine paint_mem (g := A.G) (l := [(0x0E, .set e), (0x765, .top)]) (fun t ht => ?_) fun _ => m.glob a
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rfl

attribute [local irreducible] soundCells deaf

/-- What is known at `$80E7`. -/
structure Heard (A : Area) (r : Ram) (d : Plan.Core) : Prop where
  here : At 0x80E7 0xFC d
  flags : d.p.regs.p &&& 0x3C = 0x24
  glob : ∀ a, (gAt A.G a).mem (d.p.ram a) = true
  sfx : (below 50).mem (d.p.ram 0x7C7) = true
  same : ∀ a, a < 0x800 → a ∉ soundCells → d.p.ram a = r a

/-- **The sound engine.** -/
theorem hear {A : Area} {hints : String} (ok : hearOk A hints = true) (hx : A.ext = #[]) (hev : A.ev = [3]) {c : Plan.Core}
    (h : At 0x80E4 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0) (h3 : c.p.ram 0x773 = 0)
    (m : A.Mem c.p.ram) : Reach c (Heard A c.p.ram) := by
  simp only [hearOk, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨lim, part⟩, hw⟩, hl⟩, tie⟩, fin⟩ := ok
  have fit : A.Fit (startBox []) c := ⟨h.code, h.nmiOff, ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, fun d hd => by
    simp only [startBox, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h2]
    · simp [VS.mem, h3], m.glob, fun _ _ => rfl⟩, m⟩
  have seg := Area.part lim part (fun i hi => by rw [hx] at hi; exact absurd hi (Nat.not_lt_zero i)) (List.mem_singleton.2 rfl) fit
  rw [spec_pipe hw hl hev] at seg
  refine (Reach.of_thru seg).mono ?_
  rintro d ⟨x, hx, f, _, st⟩
  have b := List.all_eq_true.1 fin x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨⟨b1, b2⟩, b3⟩ := b
  refine ⟨⟨f.hold.pc.trans b1, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp.trans b2⟩, (plainP_mem _).1 (VS.sub_sound b3 f.hold.p),
    f.mem.glob, ?_, fun a ha hn => st.1 a ?_⟩
  · obtain ⟨n, hn, t⟩ := List.any_eq_true.1 tie
    obtain ⟨row, hr, hc⟩ := (f.mem.rel n (List.mem_range.1 hn)).1
    obtain ⟨q, hq, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 t row hr)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [← e.1]; exact VS.sub_sound e.2 (hc q hq)
  · exact deaf_mem ha hn

/-- The state at `$80E7` fits `heard`. -/
theorem Heard.fits {A : Area} {r : Ram} {d : Plan.Core} (h : Heard A r d) {g : Global} (size : g.size ≤ 0x800)
    (hg : ∀ a, (gAt g a).mem (r a) = true) : Fits (heard A.G g) d.p := by
  refine ⟨h.here.pc, h.here.sp, rfl, rfl, rfl, plain_regP h.flags, h.here.i, h.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · obtain ⟨i, _, e⟩ := List.mem_map.1 ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    unfold soundSet
    split
    · rename_i e; rw [beq_iff_eq.1 e]; exact h.sfx
    · exact h.glob i
  · by_cases ha : a < 0x800
    · rw [h.same a ha fun hm => no _ (List.mem_map.2 ⟨a, hm, rfl⟩)]; exact hg a
    · rw [gAt_out size ha]; rfl

/-- A mask at `$80E4` that passes the door has what the sound engine needs. -/
theorem Fits.hears {A : Area} {n : Node} {c : Plan.Core} (h : Fits n c.p) (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0)
    (door : soundDoor ⟨A.G, A.rels, A.world, A.level⟩ n = true) :
    n.g.size ≤ 0x800 ∧ At 0x80E4 0xFC c ∧ c.p.regs.p &&& 0x3C = 0x24 ∧ c.p.ram 0x340 = 0 ∧ c.p.ram 0x773 = 0 ∧ A.Mem c.p.ram := by
  simp only [soundDoor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at door
  obtain ⟨⟨⟨⟨⟨⟨size, pc⟩, sp⟩, pr⟩, cells⟩, gl⟩, rels⟩ := door
  have b := h.exactly cells
  refine ⟨size, ⟨h.pc.trans pc, code, h.bad, h.i, off, h.sp.trans sp⟩, (plainP_mem _).1 (VS.sub_sound pr h.p),
    b.atByte _ _ (by simp), b.atByte _ _ (by simp), ⟨?_, h.maskFits gl, fun n lt => h.tie (List.all_eq_true.mp rels n (List.mem_range.mpr lt))⟩⟩
  exact ⟨b.atByte _ _ (by simp), b.atByte _ _ (by simp), b.atByte _ _ (by simp), b.atByte _ _ (by simp)⟩

#print axioms hear
end Smb.Bound.Sweep

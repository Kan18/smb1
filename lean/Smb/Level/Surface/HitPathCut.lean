import Smb.Level.Surface.HitPathKit

/-!
# Hurt or killed: the cut in front of the write to `$57`

`KillPlayer` clears his speed across at `$D958`, before `$D95D`, where the cuts `kill_ok` and `kill3` begin. To say that `$57` is as it was unless he is out of control,
the cut has to begin at `$D958`. X is 0 there (`PlayerStatus`) and 1 at the end, and `stretchJoint` wants the same of X at both ends: `shiftJoint` takes two sets.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- One case, nothing asked of the RAM, `l` known behind it. -/
def famW (W : List (UInt16 × UInt16)) (l : Cells) : List Family := [⟨W, [⟨[], [l]⟩]⟩]
theorem famW_did {W : List (UInt16 × UInt16)} {l : Cells} {r r' : Ram} (d : Did (famW W l) r r') : Has l r' ∧ ∀ a, a < 0x800 → inRanges W a = false → r' a = r a := by
  obtain ⟨F, hF, q, hq, _, ⟨l', hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨post, same⟩

/-- As `Area.familiesOk` for one case, with `x` known of X in front and `x'` behind. -/
def shiftOk (A : Area) (hints : String) (x x' : VS) (pc end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (l : Cells) : Bool :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  let e : Box := { extEntry pc s with x := x }
  let ps := build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s []
  A.limitsOk && (allOk (stepM (end_ :: V) A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags) && b.x.sub x' &&
     l.all fun c => (known A.G b c.1).sub c.2) &&
   p.aborts.isEmpty && (List.range 0x800).all (fun a => inRanges w a.toUInt16 || p.prot a.toUInt16) &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains))

theorem shift {A : Area} {hints : String} {x x' : VS} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {l : Cells}
    (hp : shiftOk A hints x x' pc end_ s w l = true) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (m : A.Mem c.p.ram) :
    Thru A.spec V c fun c' => A.Across end_ s w c.p.ram c' ∧ x'.mem c'.p.regs.x = true ∧ Has l c'.p.ram := by
  simp only [shiftOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨hl, ⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, fun _ hd => absurd hd List.not_mem_nil, m.glob, fun _ _ => rfl⟩
  refine ((calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      VS.sub_sound h4 hh.x, fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

def shiftJoint (A : Area) {hints : String} {x x' : VS} {pc e : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {l : Cells}
    (hp : shiftOk A hints x x' pc e s w l = true) (hw : saved.all (fun a => !inRanges w a) = true) : Joint A where
  cut := { stretchCut A.G x pc e s w [] [l] with after := fun b => [{ pastBox b e w l with x := x' }] }
  eff := Did (famW w l)
  need := fun _ => True
  sound := by
    intro b c hpc hpre f _
    have hh := f.hold
    simp only [stretchCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, _⟩ := hpre
    simp only [List.all_eq_true, Bool.not_eq_true'] at hw
    refine (shift hp ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans p1⟩ (mem_flags _ (VS.sub_sound p2 hh.p)) (VS.sub_sound p4 hh.x) f.mem).mono ?_
    rintro c2 ⟨a, hx, post⟩
    have g := past_fit f p1 p3 a (new := l) post
    exact ⟨⟨_, List.mem_singleton.2 rfl, ⟨g.code, g.ctrl, { g.hold with x := hx }, g.mem⟩⟩,
      ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil, ⟨_, List.mem_singleton.2 rfl, post⟩, a.same⟩,
      fun i hi => a.same i (by revert i; decide) (hw i hi)⟩

/-! ## The cuts -/

def slowW : List (UInt16 × UInt16) := [(0x57, 0x57)] ++ ((0xFC, 0xFC) :: outW)
def slowW3 : List (UInt16 × UInt16) := [(0x57, 0x57)] ++ ((0xFC, 0xFC) :: outW3)
theorem slow_ok : shiftOk late headHints (.set [0]) (.set [1]) 0xD958 0xD955 0xF5 slowW outC = true := by native_decide
theorem slow3_ok : shiftOk late headHints (.set [0]) (.set [1]) 0xD958 0xD955 0xF3 slowW3 outC = true := by native_decide
def slowJ : Joint late := shiftJoint late slow_ok (by decide)
def slowJ3 : Joint late := shiftJoint late slow3_ok (by decide)

/-- Hurt, or killed. -/
def leavesW : List (Station late) := [(.opt, outJ hurt_ok, gone), (.opt, slowJ, gone)]
def hammerW (l : Cells) : List (Station late) := [(.opt, outJ3 hurt3, awaySoft l), (.opt, slowJ3, awaySoft l)]
/-- There are three misc objects. -/
def hammersW (l : Cells) : List (Station late) := hammerW l ++ (hammerW l ++ hammerW l)
def miscW (l : Cells) : Bool :=
  late.tripOk lightR (some (0xAF2C, [bodyBox 0xAF2C])) none (tailSoftW l) (cuts2 (hammersW l)) [ctrlBox 0xAF29 (ctrlC ++ l)] []

/-- What such a cut leaves alone. -/
theorem famW_soft {W : List (UInt16 × UInt16)} {B : List UInt16} {l : Cells} (cl : ((B ++ l.map (·.1)).all fun a => decide (a < 0x800) && !inRanges W a) = true)
    {x y : Ram} (d : Did (famW W outC) x y) : Out y ∧ Softly B l x y := by
  obtain ⟨o, w⟩ := famW_did d
  have o : Out y := o (0x0E, outV) (List.mem_singleton.2 rfl)
  have cl {a : UInt16} (ha : a ∈ B ++ l.map (·.1)) : y a = x a := by
    have := List.all_eq_true.1 cl a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact w a this.1 this.2
  exact ⟨o, fun a ha => cl (List.mem_append_left _ ha), fun d hd => .inl (cl (List.mem_append_right _ (List.mem_map_of_mem hd)))⟩

theorem leavesW_soft : ∀ s ∈ effs2 leavesW, s.1 = .opt ∧ s.2.2 = { held := allKept.held, loose := outC ++ [] } ∧ ∀ x y, s.2.1 x y → Out y ∧ Softly allKept.held [] x y := by
  intro s hs
  simp only [effs2, leavesW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨rfl, rfl, fun _ _ d => famW_soft (W := outW) (by native_decide) d⟩
  · exact ⟨rfl, rfl, fun _ _ d => famW_soft (W := slowW) (by native_decide) d⟩

theorem hammersW_soft {l : Cells} (hl : l ∈ softs) : ∀ s ∈ effs2 (hammersW l), s.1 = .opt ∧ s.2.2 = { held := allBut0, loose := outC ++ l } ∧
    ∀ x y, s.2.1 x y → Out y ∧ Softly allBut0 l x y := by
  have a := List.all_eq_true.1 (by native_decide : (softs.all fun l => (allBut0 ++ l.map (·.1)).all fun a => decide (a < 0x800) && !inRanges outW3 a) = true) l hl
  have b := List.all_eq_true.1 (by native_decide : (softs.all fun l => (allBut0 ++ l.map (·.1)).all fun a => decide (a < 0x800) && !inRanges slowW3 a) = true) l hl
  have h1 : ∀ x y, (outJ3 hurt3).eff x y → Out y ∧ Softly allBut0 l x y := fun _ _ d => famW_soft (W := outW3) a d
  have h2 : ∀ x y, slowJ3.eff x y → Out y ∧ Softly allBut0 l x y := fun _ _ d => famW_soft (W := slowW3) b d
  intro s hs
  simp only [effs2, hammersW, hammerW, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> first | exact ⟨rfl, rfl, h1⟩ | exact ⟨rfl, rfl, h2⟩

end Smb.Level.Surface.Hits

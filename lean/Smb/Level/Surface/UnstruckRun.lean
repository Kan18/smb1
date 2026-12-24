import Smb.Level.Play.HeadRun
import Smb.Level.Surface.UnstruckSoon
import Smb.Level.Surface.UnstruckLast
import Smb.Level.Surface.UnstruckLoad
import Smb.Level.Surface.LaidEdge
import Smb.Level.Surface.AcheWhole

/-!
# Right of the last block his turn strikes nothing

`unstruck`: a frame from normal control, for a Mario of any size anywhere on the screen, from pixel 2751 to 3170.5: it is paused, or at the enemies' turn (`$AEF6`) the two slots of the blocks, the loader's
task and the first picture buffer are as they were at the start of the frame.
-/
namespace Smb.Level.Surface.Unstruck
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Bed Stride Open
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play

/-! ## The level's numbers -/

/-- From pixel 2751 on he strikes nothing. -/
def from_ : Nat := 2751 * 256

/-! ## His place behind his routine -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- He is not taken back by more than 4.5 pixels, whatever the scroll handler finds. -/
theorem back_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) :
    at32 a ≤ at32 (scC (mvC a v) lock lr) + 1152 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

theorem goes_back {c d : Ram} (st : Play.Stepped c d) (S : Play.Steer c) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat) : placeR c ≤ placeR d + 1152 := by
  obtain ⟨lr, hm⟩ := Wide.hc_moved st.dry.spring
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc (st.agree (steady st.dry S))).trans hm
  have k := back_c (hc c) (speed c) (c 0x723) lr (speed_ok S.speed) S.edge world (UInt16.le_iff_toNat_le.2 low) S.shown
  rw [← hd] at k
  have a1 := at32_place c
  have a2 := at32_place d
  have k := UInt32.le_iff_toNat_le.1 k
  rw [UInt32.toNat_add] at k
  simp only [show (1152 : UInt32).toNat = 1152 from rfl] at k
  omega

/-! ## The head -/

/-- What the head leaves alone. -/
def untouched : List UInt16 := kept ++ [0x71F]

/-- **The head of a frame**, from the RAM `r` behind the uploads. -/
inductive Headed (A : Area) (r : Ram) (c : Plan.Core) : Prop
  | paused (ran : A.Ran (fun r r' => (∀ a ∈ kept, r' a = r a) ∧ ∀ a ∈ poised.held, r' a = r a) r c)
  | foes (box : ∃ y ∈ Easy.middle, A.Fit y c) (saved : ∀ a ∈ saved, c.p.ram a = r a) (same : ∀ a ∈ untouched, c.p.ram a = r a)

structure Kit.Checks {A : Area} (K : Kit A) : Prop where
  start : A.startOk (cells.filter fun a => a != 0x300 && a != 0x301) = true
  gate : ∃ h, A.gateOk h cells = true
  head : ∃ h, K.headOk h = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!

theorem kept_move : ∀ a ∈ kept, a < 0x800 ∧ inRanges moveRanges a = false ∧ a ≠ 9 := by decide
theorem front_cells : (front.cells ++ st8.map (·.1)).all cells.contains = true := by native_decide

theorem front_poised {x y : Ram} (h : front.Still x y) : poised.Still x y := ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun _ hc => nomatch hc⟩
theorem front_kept {x y : Ram} (h : front.Still x y) : ∀ a ∈ kept, y a = x a := fun a ha => h.1 a (List.mem_append_right _ ha)

/-- **From `$80E4`**, behind the uploads. `sp`: he is at one of the kit's places behind his movement. -/
theorem Kit.Checks.run {A : Area} {K : Kit A} (C : K.Checks) {c : Plan.Core} (h : At 0x80E4 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (h1 : c.p.ram 0x340 = 0)
    (h2 : c.p.ram 0x773 = 0) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z : c.p.ram 0x70B = 0) (sp : Promised K.spots c.p.ram) : Thru A.spec [] c (Headed A c.p.ram) := by
  have k : A.Heads cells st8 (0xAEF6, Easy.middle) front K.js := ⟨K.lim, C.gate, C.head, front_cells, C.ext⟩
  refine (k.run h hf m h1 h2 (fun d hd => ?_) ?_).mono fun c' t => ?_
  · simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
    have h2 : b = a := h2
    subst h2
    refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
    exact Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨trivial, fun y _ h6 => sp x y (delayed (front_poised (h1.trans h3)) h4 (front_poised h5)) h6⟩, fun _ _ => trivial⟩
  · cases t with
    | halted t =>
      have st := halted (es := effs2 (K.js.drop 2)) t.rel (by simp [Kit.js, effs2])
      exact .paused ⟨t.here, t.flags, t.mem, t.two, t.same, front_kept st, (front_poised st).1⟩
    | there box same t =>
      refine .foes box same ?_
      obtain ⟨a, b, h1, h2, t⟩ := t.must
      have h2 : b = a := h2
      subst h2
      obtain ⟨a', b', h3, h4, t⟩ := t.goes
      obtain ⟨x, y, h5, h6, t⟩ := t.each
      have h4 : Counted a' b' := h4
      have h6 : Play.Stepped x y := h6
      have all : ∀ i ∈ front.held, i < 0x800 → inRanges moveRanges i = false → i ≠ 9 → i ∈ back.held → c'.p.ram i = c.p.ram i := fun i hi l n n9 hb =>
        (t.2.1 i hb).trans ((h6.same i l n).trans ((h5.1 i hi).trans ((h4.2 i n9).trans ((h1.trans h3).1 i hi))))
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · have k := kept_move i hi
        exact all i (List.mem_append_right _ hi) k.1 k.2.1 k.2.2 (List.mem_append_right _ hi)
      · rw [List.mem_singleton.1 hi]
        exact all _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The two kits -/

theorem soon_checks : soonKit.Checks := ⟨by native_decide, ⟨_, soon_gate⟩, ⟨_, soon_head⟩, Bed.Loads.spec (entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads soon_load1
  · exact Area.loads soon_load2) (by native_decide)⟩
theorem last_checks : lastKit.Checks := ⟨by native_decide, ⟨_, last_gate⟩, ⟨_, last_head⟩, Bed.Loads.spec (entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads last_load1
  · exact Area.loads last_load2) (by native_decide)⟩

/-! ## Where he is behind his routine -/

theorem in_way {y : Ram} (lo : 2744 * 256 ≤ placeR y) (hi : placeR y < 3136 * 256) : ∃ l ∈ bandsOf wayPlaces, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have h1 := (y 0x86).toNat_lt
  have h2 := (y 0x400).toNat_lt
  unfold placeR at lo hi
  have key (p a b : UInt8) (hb : (p, a, b) ∈ wayPlaces) (e : (y 0x6D).toNat = p.toNat) (l1 : a.toNat ≤ (y 0x86).toNat) (l2 : (y 0x86).toNat ≤ b.toNat) :
      ∃ l ∈ bandsOf wayPlaces, ∀ d ∈ l, d.2.mem (y d.1) = true := by
    refine ⟨_, List.mem_map.2 ⟨_, hb, rfl⟩, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · have : y 0x6D = p := UInt8.toNat_inj.1 e
      simp [VS.mem, this]
    · exact mem_bytes.2 (within_iff.2 ⟨l1, l2⟩)
  rcases (by omega : (y 0x6D).toNat = 10 ∨ (y 0x6D).toNat = 11 ∨ (y 0x6D).toNat = 12) with p | p | p
  · exact key 0xA 0xB8 0xFF (by simp [wayPlaces]) p (show 184 ≤ _ by omega) (show _ ≤ 255 by omega)
  · by_cases q : (y 0x86).toNat ≤ 0xDF
    · exact key 0xB 0 0xDF (by simp [wayPlaces]) p (Nat.zero_le _) q
    · exact key 0xB 0xE0 0xFF (by simp [wayPlaces]) p (show 224 ≤ _ by omega) (show _ ≤ 255 by omega)
  · exact key 0xC 0 0x3F (by simp [wayPlaces]) p (Nat.zero_le _) (show _ ≤ 63 by omega)

variable {r : Ram}

/-- On the way: with the screen at pixel 2879 at most. -/
theorem way_on (hale : Hale r) (size : r 0x70B = 0) (does : r 0x0E ≠ 0x0B) (lo : from_ ≤ pace r) (near : 16 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ 2879) : Promised (bandsOf wayPlaces) r := by
  intro x y dl st
  have dr : Drift r x := .of_same fun a ha => dl a (by revert a; decide) (by revert a; decide)
  have sc : Scroll.screen x = Scroll.screen r := screen_congr fun a ha => dl a (by revert a; decide) (by revert a; decide)
  have hx := dr.hale hale
  have size' : x 0x70B = 0 := (dl _ (by decide) (by decide)).trans size
  have world : (hc x).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; show _ < 65280; omega)
  have low : 16 ≤ (hc x).L.toNat := by rw [← screen_left]; omega
  obtain ⟨g, _, T'⟩ := moved_numbers (A := openLast) (w := False) (b := 0) (s := 0) (l := Scroll.screen x) hx size' (by rw [dl _ (by decide) (by decide)]; exact does)
    ⟨False.elim, False.elim, Nat.zero_le _, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  have s2 := T'.high
  have S : Play.Steer x := ⟨size', hx.firm.edge, hx.firm.shown, hx.firm.speed, hx.firm.falls⟩
  have b := goes_back st S world low
  have pp := (Wide.pace_place hx.firm.shown (UInt16.lt_trans world (by decide)) low).2
  rw [dr.pace] at pp
  have e := place_split y
  have sub := (y 0x400).toNat_lt
  have lo' : 2744 * 256 ≤ placeR y := by unfold from_ at lo; omega
  have sy : 0 < Scroll.screen y := by
    have := (screen_stepped' S st (by omega)).1
    omega
  have a := (shown_right g.firm.shown sy (by omega)).2
  exact in_way lo' (by unfold placeR; omega)

/-! ## The frame's head -/

/-- What is asked in front of the frame. `clear`: unit's `Voided` has it. -/
structure Beyond (r : Ram) : Prop where
  opened : Opened r
  keel : Keel 0 r
  clear : ∀ a ∈ gone, r a.toUInt16 = 0
  upright : Upright r
  hale : Hale r
  does : r 0x0E = 8
  free : r 0x747 = 0
  size : r 0x70B = 0
  near : 16 ≤ Scroll.screen r
  low : from_ ≤ pace r
  high : pace r ≤ 811648

/-- **How the head ends**: `s` is the RAM behind the uploads. -/
inductive Unhit (r : Ram) (c : Plan.Core) : Prop
  | paused (here : At 0x8178 0xFB c) (flags : c.p.regs.p &&& 0x3C = 0x24) (mem : last.Mem c.p.ram) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (saved : ∀ a ∈ saved, c.p.ram a = r a)
      (same : ∀ a ∈ cells, a ≠ 0x300 → a ≠ 0x301 → c.p.ram a = r a)
  | foes (s : Ram) (at_ : ∀ a ∈ cells, a ≠ 0x300 → a ≠ 0x301 → s a = r a) (mem : last.Mem c.p.ram) (box : ∃ y ∈ Easy.middle, last.Fit y c) (saved : ∀ a ∈ saved, c.p.ram a = r a)
      (same : ∀ a ∈ untouched, c.p.ram a = s a)

theorem bands_of {l : List (UInt8 × UInt8 × UInt8)} (u : Promised Bed.heights r) (v : Promised (bandsOf l) r) : Promised (bandsBy l) r := by
  intro x y dl st
  obtain ⟨a, ha, ka⟩ := u x y dl st
  obtain ⟨b, hb, kb⟩ := v x y dl st
  exact ⟨a ++ b, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨a, ha, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (ka z) (kb z)⟩

theorem promised_same {alts : List Cells} {r s : Ram} (h : Promised alts r) (e : ∀ a ∈ poised.held, s a = r a) : Promised alts s := fun x y dl st => h x y (fun a ha n => (dl a ha n).trans (e a ha)) st

/-- One area for both kits. -/
theorem Kit.Checks.unhit {A : Area} {K : Kit A} (C : K.Checks) (back : ∀ {r}, A.Mem r → last.Mem r) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : A.Mem c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z : c.p.ram 0x70B = 0) (sp : Promised K.spots c.p.ram) :
    Thru A.spec [] c (Unhit c.p.ram) := by
  refine (A.start C.start h hf h2 m).bind fun c1 R => ?_
  have w : ∀ a ∈ cells, a ≠ 0x300 → a ≠ 0x301 → c1.p.ram a = c.p.ram a := fun a ha n1 n2 =>
    R.same a (List.mem_append_right _ (List.mem_filter.2 ⟨ha, by simp [n1, n2]⟩))
  have po : ∀ a ∈ poised.held, a ∈ cells ∧ a ≠ 0x300 ∧ a ≠ 0x301 := by decide
  have kp : ∀ a ∈ kept, a ∈ cells := fun a ha => List.mem_append_right _ ha
  refine (C.run R.here R.flags R.mem R.empty R.first ((w _ (by decide) (by decide) (by decide)).trans e8) ((w _ (by decide) (by decide) (by decide)).trans z7)
    ((w _ (by decide) (by decide) (by decide)).trans z) (promised_same sp fun a ha => w a (po a ha).1 (po a ha).2.1 (po a ha).2.2)).mono fun c' t => ?_
  have sv {a : UInt16} (ha : a ∈ Smb.Level.Play.saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  cases t with
  | paused t =>
    have all : ∀ a ∈ cells, a ∈ kept ∨ a ∈ poised.held := by
      have : (cells.all fun a => kept.contains a || poised.held.contains a) = true := by native_decide
      intro a ha; simpa using List.all_eq_true.1 this a ha
    exact .paused t.here t.flags (back t.mem) t.two (fun a ha => (t.same a ha).trans (sv ha)) fun a ha n1 n2 =>
      ((all a ha).elim (t.rel.1 a) (t.rel.2 a)).trans (w a ha n1 n2)
  | foes box saved same =>
    obtain ⟨y, hy, f⟩ := box
    have M := back f.mem
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11⟩ := f.hold
    exact .foes c1.p.ram w M ⟨y, hy, ⟨f.code, f.ctrl, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, M.glob, a11⟩, M⟩⟩ (fun a ha => (saved a ha).trans (sv ha)) same

theorem soon_spec : soon.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem last_spec : last_.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

/-- **Right of the last block he strikes nothing**, touches no coin and writes nothing to the first buffer, for a Mario of any size, anywhere on the screen. -/
theorem unstruck {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : last.Mem c.p.ram) (b : Beyond c.p.ram) :
    Thru oneOne [] c (Unhit c.p.ram) := by
  have up := awaits_promised (b.upright.ahead b.hale (by rw [b.does]; decide) b.size (Open.land m))
  have n : c.p.ram 0x0E ≠ 0x0B := by rw [b.does]; decide
  have gap := b.keel.gap
  rcases b.opened.sort (keel_few b.keel) with ⟨s, far⟩ | ⟨s, far⟩
  · have x := soon_checks.unhit (fun k => ((Bed.sheet_mem sheet_soon).1 k).1) h hf h2 ((Bed.sheet_mem sheet_soon).2 ⟨m, without_holds s b.clear⟩) b.does b.free b.size
      (bands_of up (way_on b.hale b.size n b.low b.near (by omega)))
    rwa [soon_spec] at x
  · have x := last_checks.unhit (fun k => ((Bed.sheet_mem sheet_last).1 k).1) h hf h2 ((Bed.sheet_mem sheet_last).2 ⟨m, without_holds s b.clear⟩) b.does b.free b.size
      (bands_of up (places_on b.hale b.size n (by omega) b.high))
    rwa [last_spec] at x

#print axioms unstruck
#print axioms goes_back
#print axioms Kit.Checks.run
#print axioms soon_checks
#print axioms last_checks
#print axioms way_on
end Smb.Level.Surface.Unstruck

import Smb.Level.Play.HurtRead

/-!
# An even frame turn by turn, and the theorem for all frames

`Cls r n x`: what `n` turns have made of him since the enemies' start `r`. `Area.Hurts.injured`: from normal control at the enemies, any size, any contact: if `$0E` is `$A` at the end of the frame, it is
`Injured` with `r`. The checks are `Legs` (even frames) and `Tails` (odd ones, and while he blinks).
-/
namespace Smb.Level.Play.Hurt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

variable {A : Area} {k : Area.Hurts A} {r x y a b : Ram} {m : Follow} {n : Nat}

theorem one_says {a : UInt16} {v : VS} (h : v.mem (r a) = true) : Says [(a, v)] r := fun d hd => by rw [List.mem_singleton.1 hd]; exact h
theorem Says.cons {a : UInt16} {v : VS} {l : Cells} (h : v.mem (r a) = true) (t : Says l r) : Says ((a, v) :: l) r := fun d hd =>
  (List.mem_cons.1 hd).elim (fun e => by rw [e]; exact h) (t d)
theorem Says.nil : Says [] r := fun _ h => absurd h List.not_mem_nil
theorem Says.byte {a : UInt16} {v : UInt8} {l : Cells} (h : Says l r) (m : (a, VS.set [v]) ∈ l) : r a = v := by simpa [VS.mem] using h _ m

/-! ## What is checked for an area -/

/-- The checks of whole frames: odd ones, and those in which he blinks. The even ones are cut into turns (HurtLegs.lean). -/
structure Area.Hurts.Tails {A : Area} (k : Area.Hurts A) : Prop where
  odd : A.tripOk tailH none none freeM (cuts2 k.tailJs) [oddAt] [] = true
  low : A.tripOk tailH none none powerM (cuts2 k.calmJs) [blinkAt false] [] = true
  high : A.tripOk tailH none none powerM (cuts2 k.calmJs) [blinkAt true] [] = true

/-- **The checks of an even frame.** -/
structure Area.Hurts.Legs {A : Area} (k : Area.Hurts A) : Prop where
  fire : ∀ v ∈ ([[0, 1], [2]] : List (List UInt8)), A.tripOk tailHints (some (0xAF05, [endB 0xAF05 0])) none freeL [] [tailAt [] [(0x756, .set v)]] [] = true
  next : ∀ j ∈ ([0, 1, 2, 3, 4] : List Foe), A.tripOk tailH (some (0xAF05, [endB 0xAF05 (j + 1)])) none restM [] [endB 0xAF08 j] [] = true
  free : ∀ j : Foe, ∃ h, A.tripOk h (some (0xAF08, [endB 0xAF08 j])) none freeL (cuts2 (k.turnJs j)) [freeB j] [] = true
  bounce : ∀ j : Foe, A.tripOk tailH (some (0xAF08, [endB 0xAF08 j])) none (bounceL j) (cuts2 k.againJs) [bounceB j] [] = true
  gone : ∀ j : Foe, A.tripOk tailH (some (0xAF08, [endB 0xAF08 j])) none restM [] [goneB 0xAF05 j] [] = true
  over : A.tripOk tailH none none powerM (cuts2 k.lastJs) [overB] [] = true
  lost : A.tripOk tailH none none lostL (cuts2 k.goneJs) [goneB 0xAF08 5] [] = true

/-! ## The class -/

/-- He is hurt since `r`. -/
structure Hit (r x : Ram) : Prop where
  new : Says hurtNew x
  same : ∀ a ∈ kept, x a = r a
  calm : x 0x791 = 0

inductive Cls (r : Ram) (n : Nat) (x : Ram) : Prop
  | free (same : ∀ a ∈ freeL.held, x a = r a) (none : r 0x791 = 0)
  | bounced (nine : x 0x09 = r 0x09) (does : x 0x0E = 8) (size : x 0x70B = 0) (run : x 0x747 = 0) (clear : x 0x79E = 0) (count : (stomps n).mem (x 0x791) = true)
  | gone (size : x 0x70B = 0) (stop : x 0x747 = 0xFF) (who : x 0x0E ∈ ([9, 0xB, 0xC] : List UInt8) ∨ Hit r x)

/-- `r`: at the enemies. -/
structure Fresh (r : Ram) : Prop where
  does : r 0x0E = 8
  size : r 0x70B = 0
  run : r 0x747 = 0
  clear : r 0x79E = 0
  even : evens.mem (r 0x09) = true

private theorem free_rest : ∀ a ∈ freeL.held, a ∈ restM.held := by decide
private theorem kept_rest : ∀ a ∈ kept, a ∈ restM.held := by decide
private theorem new_rest : ∀ d ∈ hurtNew.map (·.1), d ∈ restM.held := by decide
private theorem kept_free : ∀ i ∈ kept, i ∈ freeL.held ∧ i < 0x800 ∧ inRanges (hurtW 0x1F5) i = false := by decide

theorem Hit.still (h : Hit r x) (e : ∀ a ∈ restM.held, y a = x a) : Hit r y :=
  ⟨fun d hd => by rw [e _ (new_rest _ (List.mem_map_of_mem hd))]; exact h.new d hd, fun a ha => (e a (kept_rest a ha)).trans (h.same a ha), (e _ (by decide)).trans h.calm⟩
theorem Cls.still (h : Cls r n x) (e : ∀ a ∈ restM.held, y a = x a) : Cls r n y := by
  cases h with
  | free s z => exact .free (fun a ha => (e a (free_rest a ha)).trans (s a ha)) z
  | bounced n d s u c t =>
    exact .bounced ((e _ (by decide)).trans n) ((e _ (by decide)).trans d) ((e _ (by decide)).trans s) ((e _ (by decide)).trans u) ((e _ (by decide)).trans c) (by rw [e _ (by decide)]; exact t)
  | gone s t w => exact .gone ((e _ (by decide)).trans s) ((e _ (by decide)).trans t) (w.imp (fun w => by rw [e _ (by decide)]; exact w) (·.still e))

theorem stomps_ne {v : UInt8} (hn : n ≤ 6) (h : (stomps n).mem v = true) : v ≠ 0 := by
  rintro rfl
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
theorem stomps_low {v : UInt8} (h : v = 1 ∨ v = 2) : (stomps (n + 1)).mem v = true := by
  simp only [stomps, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  rcases h with rfl | rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
theorem stomps_up {v : UInt8} (h : (stomps n).mem v = true) : (stomps (n + 1)).mem v = true := by
  simp only [stomps, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at *
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, by omega, e⟩

/-! ## A turn -/

/-- The last station of a turn: a power-up, or none. -/
theorem power_part (hm : 0x70B ∈ m.held) (t : Trip false true m (effs2 [(.opt, k.powerJ, powerL)]) x y) :
    m.Still x y ∨ (y 0x70B = x 0x70B ∧ y 0x747 = 0xFF ∧ y 0x0E ∈ ([9, 0xB, 0xC] : List UInt8)) := by
  rcases Trip.opt t with t | ⟨u, v, s, d, t⟩
  · exact .inl t.2
  · have d : Struck [9, 0xC] u v := d
    have e : ∀ a ∈ powerL.held, y a = v a := t.2.1
    refine .inr ⟨((e _ (by decide)).trans (d.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide))).trans (s.1 _ hm), (e _ (by decide)).trans d.2.1, ?_⟩
    rw [e _ (by decide)]
    have := d.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    exact this.elim .inl fun h => .inr (.inr h)

/-- What an injury in the turn leaves. -/
theorem injure_part (hm : 0x70B ∈ m.held) (z : x 0x70B = 0) (t : Trip false true m (effs2 [(.opt, k.injureJ, restM), (.opt, k.powerJ, powerL)]) x y) :
    m.Still x y ∨ (y 0x70B = 0 ∧ y 0x747 = 0xFF ∧ (y 0x0E ∈ ([9, 0xB, 0xC] : List UInt8) ∨ ∃ a b, m.Still x a ∧ (Says byFoe a ∨ Says byElse a) ∧ Says hurtNew b ∧
      (∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) ∧ ∀ i ∈ restM.held, y i = b i)) := by
  rcases Trip.opt t with t | ⟨a, b, s, d, t⟩
  · exact (power_part (k := k) hm t).imp id fun ⟨a, b, c⟩ => ⟨a.trans z, b, .inl c⟩
  · have za : a 0x70B = 0 := (s.1 _ hm).trans z
    have fin (zb : b 0x70B = 0) (f : b 0x747 = 0xFF) (g : (∀ i ∈ restM.held, y i = b i) → y 0x0E ∈ ([9, 0xB, 0xC] : List UInt8) ∨ ∃ a b, m.Still x a ∧ (Says byFoe a ∨ Says byElse a) ∧
        Says hurtNew b ∧ (∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) ∧ ∀ i ∈ restM.held, y i = b i) :
        y 0x70B = 0 ∧ y 0x747 = 0xFF ∧ (y 0x0E ∈ ([9, 0xB, 0xC] : List UInt8) ∨ ∃ a b, m.Still x a ∧ (Says byFoe a ∨ Says byElse a) ∧
          Says hurtNew b ∧ (∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) ∧ ∀ i ∈ restM.held, y i = b i) := by
      rcases power_part (k := k) (m := restM) (by decide) t with e | ⟨p, q, w⟩
      · have e : ∀ i ∈ restM.held, y i = b i := e.1
        exact ⟨(e _ (by decide)).trans zb, (e _ (by decide)).trans f, g e⟩
      · exact ⟨p.trans zb, q, .inl w⟩
    refine .inr ?_
    rcases injure_eff (k := k) d with ⟨n, e⟩ | ⟨p, n, e⟩
    · refine fin (e.trans za) (n.byte (by simp [killNew])) fun q => .inl ?_
      rw [q _ (by decide), n.byte (v := 0xB) (by simp [killNew])]; decide
    · exact fin ((e _ (by decide) (by decide)).trans za) (n.byte (by simp [hurtNew])) fun q => .inr ⟨a, b, s, p, n, e, q⟩

variable {j : Foe}

theorem free_turn (F : Fresh r) (z : r 0x791 = 0) (h : ∀ a ∈ freeL.held, x a = r a) (t : Trip false true freeL (effs2 (k.turnJs j)) x y) : Cls r (j.val + 1) y := by
  have ex {a : UInt16} (m : a ∈ freeL.held) : x a = r a := h a m
  rcases Trip.opt t with t | ⟨u, v, s, d, t⟩
  · rcases injure_part (k := k) (m := freeL) (by decide) ((ex (by decide)).trans F.size) t with s | ⟨p, q, w⟩
    · exact .free (fun a ha => (s.1 a ha).trans (h a ha)) z
    · refine .gone p q (w.imp id fun ⟨a, b, s, _, new, same, e⟩ => ?_)
      have to : ∀ i ∈ kept, y i = r i := fun i hi => by
        obtain ⟨k1, k2, k3⟩ := kept_free i hi
        exact (((e i (kept_rest i hi)).trans (same i k2 k3)).trans (s.1 i k1)).trans (h i k1)
      exact ⟨fun d hd => by rw [e _ (new_rest _ (List.mem_map_of_mem hd))]; exact new d hd, to, (to _ (by decide)).trans z⟩
  · obtain ⟨c, ev, o⟩ := stomp_eff (k := k) (j := j) d
    have ev' {a : UInt16} (m : a ∈ freeL.held) (l : a < 0x800) (n : a ≠ 0x791) : v a = r a := ((o a l n).trans (s.1 a m)).trans (h a m)
    have v9 := ev' (a := 9) (by decide) (by decide) (by decide)
    have count {w : Ram} (e : (bounceL j).Still v w) : (stomps (j.val + 1)).mem (w 0x791) = true := by
      rcases e.2 (0x791, stomps (j.val + 1)) (List.mem_singleton.2 rfl) with e | e
      · have e : w 0x791 = v 0x791 := e
        rw [e]; exact stomps_low c
      · exact e
    rcases injure_part (k := k) (m := bounceL j) (by simp [bounceL]) ((ev' (by decide) (by decide) (by decide)).trans F.size) t with e | ⟨p, q, w⟩
    · have l {a : UInt16} (m : a ∈ ([9, 0x0E, 0x70B, 0x747, 0x79E] : List UInt16)) : y a = v a := e.1 a m
      exact .bounced ((l (by decide)).trans v9) (((l (by decide)).trans (ev' (by decide) (by decide) (by decide))).trans F.does) (((l (by decide)).trans (ev' (by decide) (by decide) (by decide))).trans F.size)
        (((l (by decide)).trans (ev' (by decide) (by decide) (by decide))).trans F.run) (((l (by decide)).trans (ev' (by decide) (by decide) (by decide))).trans F.clear) (count e)
    · refine .gone p q (w.imp id fun ⟨a, b, s, pre, _⟩ => ?_)
      exfalso
      rcases pre with p | p
      · exact stomps_ne (by have := j.isLt; omega) (count s) (p.byte (by simp [byFoe]))
      · have o : odds.mem (a 9) = true := p (9, odds) (by simp [byElse])
        rw [s.1 9 (by simp [bounceL]), v9] at o
        have o := mem_bytes.1 o
        have ev := mem_bytes.1 F.even
        simp only [beq_iff_eq] at o ev
        rw [ev] at o; exact absurd o (by decide)

theorem bounce_turn (d8 : x 0x0E = 8) (nine : x 0x09 = r 0x09) (size : x 0x70B = 0) (run : x 0x747 = 0) (clear : x 0x79E = 0) (count : (stomps j.val).mem (x 0x791) = true)
    (t : Trip false true (bounceL j) (effs2 k.againJs) x y) : Cls r (j.val + 1) y := by
  rcases power_part (k := k) (m := bounceL j) (by simp [bounceL]) t with e | ⟨p, q, w⟩
  · have l {a : UInt16} (m : a ∈ ([9, 0x0E, 0x70B, 0x747, 0x79E] : List UInt16)) : y a = x a := e.1 a m
    refine .bounced ((l (by decide)).trans nine) ((l (by decide)).trans d8) ((l (by decide)).trans size) ((l (by decide)).trans run) ((l (by decide)).trans clear) ?_
    rcases e.2 (0x791, stomps (j.val + 1)) (List.mem_singleton.2 rfl) with e | e
    · have e : y 0x791 = x 0x791 := e
      rw [e]; exact stomps_up count
    · exact e
  · exact .gone (p.trans size) q (.inl w)

/-! ## Between the turns -/

/-- In or behind slot `j`'s turn. -/
structure Slot (A : Area) (pc : UInt16) (j : Foe) (c : Plan.Core) : Prop where
  here : At pc 0xF9 c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem c.p.ram
  x : (VS.set [j.x]).mem c.p.regs.x = true
  cells : Says (slotCells j [] [] []) c.p.ram

theorem Slot.fit {pc : UInt16} {c : Plan.Core} (h : Slot A pc j c) {lo mid hi : Cells} (h1 : Says lo c.p.ram) (h2 : Says mid c.p.ram) (h3 : Says hi c.p.ram) : A.Fit (slotAt pc j lo mid hi) c := by
  refine ⟨h.here.code, h.here.nmiOff, ⟨h.here.pc, h.here.sp, rfl, h.x, rfl, flags_mem _ h.flags, h.here.i, h.here.bad, fun d hd => ?_, h.mem.glob, fun _ _ => rfl⟩, h.mem⟩
  simp only [slotAt, slotCells, List.mem_cons, List.mem_append] at hd
  have g (m : d ∈ slotCells j [] [] []) := h.cells d m
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact g (by simp [slotCells, hd])
  · exact h1 d hd
  · exact g (by simp [slotCells, hd])
  · exact g (by simp [slotCells, hd])
  · exact g (by simp [slotCells, hd])
  · exact g (by simp [slotCells, hd])
  · exact h2 d hd
  · exact g (by simp [slotCells, hd])
  · exact h3 d hd
theorem Slot.of_fit {pc : UInt16} {c : Plan.Core} (f : A.Fit (endB pc j) c) : Slot A pc j c :=
  ⟨⟨f.hold.pc, f.code, f.hold.bad, f.hold.i, f.ctrl, f.hold.sp⟩, mem_flags _ f.hold.p, f.mem, f.hold.x, f.hold.cells⟩

theorem byte_says {a : UInt16} {v : UInt8} {l : Cells} (e : r a = v) (t : Says l r) : Says ((a, .set [v]) :: l) r := t.cons (by simp [VS.mem, e])

section
variable (free : ∀ r, k.need r) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (L : k.Legs)
include ext L

/-- A leg from one box to another. -/
theorem leg_to {pc : UInt16} {j' : Foe} {B : Box} {m : Follow} {js : List (Station A)} {h : String} (ok : A.tripOk h (some (pc, [endB pc j'])) none m (cuts2 js) [B] [] = true)
    (need : ∀ i ∈ js, ∀ r, i.2.1.need r) (opt : ∀ s ∈ effs2 js, s.1 ≠ .gate) {c : Plan.Core} (f : A.Fit B c) :
    Thru A.spec V c fun c' => Slot A pc j' c' ∧ Trip false true m (effs2 js) c.p.ram c'.p.ram := by
  refine (Area.trip k.lim ext js _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (Needs2.trivial need _)).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact (Trip.not_whole t opt).elim
  | fit l e box _ t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨.of_fit f, t⟩

theorem turn_leg (F : Fresh r) {c : Plan.Core} (h : Slot A 0xAF05 j c) (q : Cls r j.val c.p.ram) :
    Thru A.spec V c fun c' => Slot A 0xAF08 j c' ∧ Cls r (j.val + 1) c'.p.ram := by
  have q' := q
  cases q with
  | free s z =>
    have e {a : UInt16} (m : a ∈ freeL.held) : c.p.ram a = r a := s a m
    obtain ⟨hint, ok⟩ := L.free j
    refine (leg_to ext L ok (fun i hi r => ?_) (fun s hs => ?_) (h.fit (Says.cons (by rw [e (by decide)]; exact F.even) (byte_says ((e (by decide)).trans F.does) .nil))
      (byte_says ((e (by decide)).trans F.size) (byte_says ((e (by decide)).trans F.run) .nil)) (byte_says ((e (by decide)).trans z) (byte_says ((e (by decide)).trans F.clear) .nil)))).mono
      fun c' ⟨h', t⟩ => ⟨h', free_turn (k := k) F z s t⟩
    · simp only [Area.Hurts.turnJs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact True.intro
      · exact ⟨True.intro, True.intro⟩
      · exact True.intro
    · simp only [effs2, Area.Hurts.turnJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp
  | bounced n d s u cl t =>
    refine (leg_to ext L (L.bounce j) (fun i hi r => ?_) (fun s hs => ?_) (h.fit (Says.cons (by rw [n]; exact F.even) (byte_says d .nil)) (byte_says s (byte_says u .nil))
      (Says.cons t (byte_says cl .nil)))).mono fun c' ⟨h', w⟩ => ⟨h', bounce_turn (k := k) d n s u cl t w⟩
    · rw [List.mem_singleton.1 hi]; exact True.intro
    · simp only [effs2, Area.Hurts.againJs, List.map_cons, List.map_nil, List.mem_singleton] at hs
      rw [hs]; simp
  | gone s t w =>
    refine (leg_to (js := []) ext L (L.gone j) (by simp) (by simp [effs2]) (h.fit (one_says ?_) (byte_says s (byte_says t .nil)) .nil)).mono fun c' ⟨h', w'⟩ => ⟨h', ?_⟩
    · rcases w with w | w
      · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at w ⊢
        exact w.elim .inl fun w => .inr (.inr w)
      · rw [w.new.byte (v := 0xA) (by simp [hurtNew])]; decide
    · cases q'.still w'.2.1 with
      | free s z => exact .free s z
      | bounced n d s u c t => exact .bounced n d s u c (stomps_up t)
      | gone s t w => exact .gone s t w

theorem next_leg (hj : j ∈ ([0, 1, 2, 3, 4] : List Foe)) {c : Plan.Core} (h : Slot A 0xAF08 j c) (q : Cls r n c.p.ram) : Thru A.spec V c fun c' => Slot A 0xAF05 (j + 1) c' ∧ Cls r n c'.p.ram :=
  (leg_to (js := []) ext L (L.next j hj) (by simp) (by simp [effs2]) (h.fit .nil .nil .nil)).mono fun _ ⟨h', t⟩ => ⟨h', q.still t.2.1⟩

include free
/-- **Behind the sixth turn.** -/
theorem rest_leg (F : Fresh r) {c : Plan.Core} (h : Slot A 0xAF08 5 c) (q : Cls r 6 c.p.ram) : Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured r c'.p.ram) := by
  have force {l : List (Station A)} {m : Follow} (hl : l = [(.opt, k.forceJ, killM), (.must, k.loadJ, m)]) : ∀ i ∈ l, ∀ r, i.2.1.need r := by
    subst hl
    intro i hi r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨True.intro, True.intro⟩
    · exact free r
  have over (ev : evens.mem (c.p.ram 9) = true) (d : c.p.ram 0x0E = 8) (s : c.p.ram 0x70B = 0) (u : c.p.ram 0x747 = 0) :
      Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured r c'.p.ram) := by
    refine (Area.trip k.lim ext k.lastJs _ _ _ _ L.over (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.fit (Says.cons ev (byte_says d .nil)) (byte_says s (byte_says u .nil)) .nil)
      (Needs2.trivial (force rfl) _)).mono fun c' t => ?_
    cases t with
    | fit l e => cases e
    | done a _ _ _ _ t =>
      refine ⟨a.pc, fun x => ?_⟩
      have hm : (0x0E : UInt16) ∈ powerM.held := by decide
      have load {m : Follow} {w : Ram} (t : Trip true true m (effs2 [(.must, k.loadJ, powerM)]) w c'.p.ram) : ∃ y, m.Still w y ∧ c'.p.ram 0x0E = y 0x0E := by
        obtain ⟨u, v, s, d, t⟩ := t.must
        have d : ∀ a ∈ restM.held, v a = u a := d.2
        exact ⟨u, s, (t.2.1 _ hm).trans (d _ (by decide))⟩
      rcases Trip.opt t with t | ⟨u, v, _, e, t⟩
      · obtain ⟨y, s, e⟩ := load t
        rw [e, s.1 _ hm, d] at x; exact absurd x (by decide)
      · obtain ⟨y, s, e'⟩ := load t
        rw [e', kill_stays s (force_eff (k := k) e)] at x; exact absurd x (by decide)
  cases q with
  | free s z =>
    have e {a : UInt16} (m : a ∈ freeL.held) : c.p.ram a = r a := s a m
    exact over (by rw [e (by decide)]; exact F.even) ((e (by decide)).trans F.does) ((e (by decide)).trans F.size) ((e (by decide)).trans F.run)
  | bounced n d s u => exact over (by rw [n]; exact F.even) d s u
  | gone s t w =>
    refine (Area.trip k.lim ext k.goneJs _ _ _ _ L.lost (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.fit (one_says ?_) (byte_says s (byte_says t .nil)) .nil)
      (Needs2.trivial (force rfl) _)).mono fun c' T => ?_
    · rcases w with w | w
      · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at w ⊢
        exact w.elim .inl fun w => .inr (.inr w)
      · rw [w.new.byte (v := 0xA) (by simp [hurtNew])]; decide
    cases T with
    | fit l e => cases e
    | done a _ _ _ _ t =>
      refine ⟨a.pc, fun x => ?_⟩
      have load {m : Follow} {w : Ram} (t : Trip true true m (effs2 [(.must, k.loadJ, restM)]) w c'.p.ram) : ∃ y, m.Still w y ∧ ∀ a ∈ restM.held, c'.p.ram a = y a := by
        obtain ⟨u, v, s, d, t⟩ := t.must
        have d : ∀ a ∈ restM.held, v a = u a := d.2
        exact ⟨u, s, fun a ha => (t.2.1 a ha).trans (d a ha)⟩
      rcases Trip.opt t with t | ⟨u, v, _, e, t⟩
      · obtain ⟨y, s, e⟩ := load t
        have e' : ∀ a ∈ hurtM.held, c'.p.ram a = c.p.ram a := fun a ha => (e a (List.mem_cons_of_mem _ ha)).trans (s.1 a ha)
        rcases w with w | w
        · rw [← e' _ (by decide), x] at w; exact absurd w (by decide)
        · have six : c'.p.ram 0x756 = c.p.ram 0x756 := by
            have z : c.p.ram 0x756 = 0 := w.new.byte (by simp [hurtNew])
            rw [e _ (by decide)]
            exact (s.2 (0x756, .set [0]) (List.mem_singleton.2 rfl)).elim id fun v => (show y 0x756 = 0 by simpa [VS.mem] using v).trans z.symm
          have w := w.still fun a ha => (List.mem_cons.1 ha).elim (fun h => by rw [h]; exact six) (e' a)
          exact ⟨x, w.new.byte (by simp [hurtNew]), w.new.byte (by simp [hurtNew]), w.new.byte (by simp [hurtNew]), w.new.byte (by simp [hurtNew]), w.new.byte (by simp [hurtNew]), w.same, .inl w.calm⟩
      · obtain ⟨y, s, e'⟩ := load t
        rw [e' _ (by decide), kill_stays s (force_eff (k := k) e)] at x; exact absurd x (by decide)

/-- **An even frame in which he does not blink.** -/
theorem even_run {c : Plan.Core} (m : A.Mem c.p.ram) (fit : ∀ {lo hi : Cells}, Says lo c.p.ram → Says hi c.p.ram → A.Fit (tailAt lo hi) c) (F : Fresh c.p.ram) (w : c.p.ram 0x791 = 0 ∨ c.p.ram 0x791 = 1) :
    Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured c.p.ram c'.p.ram) := by
  obtain ⟨v, hv, six⟩ : ∃ v ∈ ([[0, 1], [2]] : List (List UInt8)), (VS.set v).mem (c.p.ram 0x756) = true := by
    have : c.p.ram 0x756 = 0 ∨ c.p.ram 0x756 = 1 ∨ c.p.ram 0x756 = 2 := by simpa [VS.mem] using VS.sub_sound k.size (m.glob 0x756)
    rcases this with e | e | e
    · exact ⟨_, List.mem_cons_self, by rw [e]; decide⟩
    · exact ⟨_, List.mem_cons_self, by rw [e]; decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [e]; decide⟩
  refine (leg_to (js := []) ext L (L.fire v hv) (by simp) (by simp [effs2]) (fit .nil (one_says six))).bind fun c0 ⟨h0, t⟩ => ?_
  have q0 : Cls c.p.ram 0 c0.p.ram := by
    have s : ∀ a ∈ freeL.held, c0.p.ram a = c.p.ram a := t.2.1
    have e {a : UInt16} (m : a ∈ freeL.held) : c0.p.ram a = c.p.ram a := s a m
    rcases w with w | w
    · exact .free s w
    · exact .bounced (e (by decide)) ((e (by decide)).trans F.does) ((e (by decide)).trans F.size) ((e (by decide)).trans F.run) ((e (by decide)).trans F.clear) (by rw [e (by decide), w]; decide)
  refine (turn_leg (j := 0) ext L F h0 q0).bind fun c1 ⟨h1, q1⟩ => (next_leg (j := 0) ext L (by decide) h1 q1).bind fun c1 ⟨h1, q1⟩ => ?_
  refine (turn_leg (j := 1) ext L F h1 q1).bind fun c1 ⟨h1, q1⟩ => (next_leg (j := 1) ext L (by decide) h1 q1).bind fun c1 ⟨h1, q1⟩ => ?_
  refine (turn_leg (j := 2) ext L F h1 q1).bind fun c1 ⟨h1, q1⟩ => (next_leg (j := 2) ext L (by decide) h1 q1).bind fun c1 ⟨h1, q1⟩ => ?_
  refine (turn_leg (j := 3) ext L F h1 q1).bind fun c1 ⟨h1, q1⟩ => (next_leg (j := 3) ext L (by decide) h1 q1).bind fun c1 ⟨h1, q1⟩ => ?_
  refine (turn_leg (j := 4) ext L F h1 q1).bind fun c1 ⟨h1, q1⟩ => (next_leg (j := 4) ext L (by decide) h1 q1).bind fun c1 ⟨h1, q1⟩ => ?_
  exact (turn_leg (j := 5) ext L F h1 q1).bind fun c1 ⟨h1, q1⟩ => rest_leg free ext L F h1 q1
end

/-! ## The run -/

theorem tail_need (free : ∀ r, k.need r) : ∀ j ∈ k.tailJs, ∀ r, j.2.1.need r := by
  intro j hj r
  simp only [Area.Hurts.tailJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact ⟨True.intro, True.intro⟩
  · exact True.intro
  · exact ⟨True.intro, True.intro⟩
  · exact True.intro
  · exact free r

theorem calm_need (free : ∀ r, k.need r) : ∀ j ∈ k.calmJs, ∀ r, j.2.1.need r := by
  intro j hj r
  simp only [Area.Hurts.calmJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, True.intro⟩
  · exact free r

/-- **The enemies' half of a frame that ends with an injury**, for any size and any contact; `b` are the cells of the frame's body, as `tailBox` has them. -/
theorem Area.Hurts.injured (k : Area.Hurts A) (free : ∀ r, k.need r) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (ok : k.Tails) (L : k.Legs)
    {c : Plan.Core} (h : At 0xAEF6 0xF9 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram)
    (b : Says [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0, 6])] c.p.ram)
    (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (w : c.p.ram 0x791 = 0 ∨ c.p.ram 0x791 = 1) :
    Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured c.p.ram c'.p.ram) := by
  have fit {lo hi : Cells} (h1 : Says lo c.p.ram) (h2 : Says hi c.p.ram) : A.Fit (tailAt lo hi) c := by
    refine ⟨h.code, h.nmiOff, ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, fun d hd => ?_, m.glob, fun _ _ => rfl⟩, m⟩
    simp only [tailAt, tailBox, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (((hd | rfl | rfl | rfl | rfl | rfl) | rfl) | rfl | hd) | rfl
    · exact h1 d hd
    · simp [VS.mem, e]
    · exact b _ (by simp)
    · exact b _ (by simp)
    · exact b _ (by simp)
    · exact b _ (by simp)
    · simp [VS.mem, z]
    · simp [VS.mem, z7]
    · exact h2 d hd
    · exact b _ (by simp)
  have hit {lo hi : Cells} (ok : A.tripOk tailH none none freeM (cuts2 k.tailJs) [tailAt lo hi] [] = true) (h1 : Says lo c.p.ram) (h2 : Says hi c.p.ram) :
      Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured c.p.ram c'.p.ram) := by
    refine (Area.trip k.lim ext k.tailJs _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (fit h1 h2) (Needs2.trivial (tail_need free) _)).mono fun c' t => ?_
    cases t with
    | done a _ _ _ _ t => exact ⟨a.pc, read e t⟩
    | fit l e => cases e
  have calm {lo hi : Cells} (ok : A.tripOk tailH none none powerM (cuts2 k.calmJs) [tailAt lo hi] [] = true) (h1 : Says lo c.p.ram) (h2 : Says hi c.p.ram) :
      Thru A.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured c.p.ram c'.p.ram) := by
    refine (Area.trip k.lim ext k.calmJs _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (fit h1 h2) (Needs2.trivial (calm_need free) _)).mono fun c' t => ?_
    cases t with
    | done a _ _ _ _ t => exact ⟨a.pc, fun x => absurd x (calm_read (k := k) e t)⟩
    | fit l e => cases e
  by_cases bl : c.p.ram 0x79E = 0
  · have bl : (VS.set [0]).mem (c.p.ram 0x79E) = true := by simp [VS.mem, bl]
    have par : evens.mem (c.p.ram 9) = true ∨ odds.mem (c.p.ram 9) = true := by
      simp only [evens, odds, mem_bytes, beq_iff_eq]
      generalize c.p.ram 9 = u; bv_decide
    rcases par with p | p
    · exact even_run free ext L m (fun h1 h2 => fit h1 h2) ⟨e, z, z7, by simpa [VS.mem] using bl, p⟩ w
    · exact hit ok.odd (one_says p) (one_says bl)
  · have none_ : Says [] c.p.ram := fun _ h => absurd h List.not_mem_nil
    have half : (blinks false).mem (c.p.ram 0x79E) = true ∨ (blinks true).mem (c.p.ram 0x79E) = true := by
      simp only [blinks, mem_bytes, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      revert bl; generalize c.p.ram 0x79E = u; intro bl; bv_decide
    rcases half with p | p
    · exact calm ok.low none_ (one_says p)
    · exact calm ok.high none_ (one_says p)

#print axioms Area.Hurts.injured
end Smb.Level.Play.Hurt

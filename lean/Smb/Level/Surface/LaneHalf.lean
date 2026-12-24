import Smb.Level.Surface.LaneTurn
import Smb.Level.Surface.LaneTail
import Smb.Level.Surface.LaneFire0
import Smb.Level.Surface.LaneFire1

/-!
# Both goombas in their lanes from the enemies to the end of the frame

`half_lanes`: from `$AEF6`, whatever he is doing, both slots in their lanes, row 11 as `Soled` says and the goombas over the columns 160 to 183: at the end of the handler
both slots are in their lanes. The fireballs, all six turns, the hammers, the timer and the loader are in it.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

variable {r r' : Ram} {c : Plan.Core} {k : Foe}

/-! ## The slots 2 to 5 -/

/-- The slots 2 to 5. -/
structure Others (r : Ram) : Prop where
  rest : ∀ k ∈ ([2, 3, 4] : List Foe), Has (offC k) r ∨ Has (flagC k) r
  six : Has (offC 5) r ∨ Has itemK r

theorem _root_.Smb.Level.Surface.Herd.others {n0 n1 : Nat} (h : Herd n0 n1 r) : Others r := ⟨h.rest, h.six⟩

/-- In a lane is a class of `Herd`, after enough movements. -/
theorem Lane.walker (h : Lane k r) : Walker 1000000 r k := by
  obtain ⟨q, h⟩ := h
  cases q with
  | off => exact .off h
  | flag => exact .flag h
  | dead => exact .dead h
  | live =>
    refine .live (fun d hd => ?_) ⟨by omega, ?_⟩
    · simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h (k.on, _) (by simp [laneC, rowOn])
      · exact h (k.kind, _) (by simp [laneC, rowOn])
      · exact VS.sub_sound (by decide : (VS.set [0, 4]).sub (.set [0, 1, 2, 3, 4]) = true) (h (k.state, _) (by simp [laneC, rowOn]))
      · exact h (k.speed, _) (by simp [laneC, rowOn])
    · have a := (r k.page).toNat_lt; have b := (r k.pixel).toNat_lt; have d := (r k.force).toNat_lt
      unfold foeFine foeSpot; omega
theorem herd_of (h0 : Lane 0 r) (h1 : Lane 1 r) (o : Others r) : Herd 1000000 1000000 r := ⟨h0.walker, h1.walker, o.rest, o.six⟩

theorem Others.same (h : Others r) (e : ∀ a ∈ looks, r' a = r a) : Others r' := by
  have m {j : Foe} (hj : j ∈ ([2, 3, 4, 5] : List Foe)) : ∀ a ∈ lookOf j, r' a = r a := fun a ha => e a (List.mem_flatMap.2 ⟨j, hj, ha⟩)
  have l (j : Foe) {q : Cells} (hq : q = offC j ∨ q = flagC j) : ∀ d ∈ q, d.1 ∈ lookOf j := by
    rintro d hd
    rcases hq with rfl | rfl
    · rw [List.mem_singleton.1 hd]; simp [lookOf]
    · simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]
  exact ⟨fun j hj => have hj' := (by decide : ∀ k ∈ ([2, 3, 4] : List Foe), k ∈ ([2, 3, 4, 5] : List Foe)) j hj
    (h.rest j hj).imp (·.same fun d hd => m hj' _ (l j (.inl rfl) d hd)) (·.same fun d hd => m hj' _ (l j (.inr rfl) d hd)),
    h.six.imp (·.same fun d hd => m (j := 5) (by decide) _ (l 5 (.inl rfl) d hd)) (·.same fun d hd => m (j := 5) (by decide) _ (by rw [List.mem_singleton.1 hd]; decide))⟩

/-- **Between two pieces**, all of the slots, and what `h` says of him (`HoldTo`). `n` counts: 0, then 1 and 2 behind the turns of slot 0 and slot 1
(`Within`), 3 behind the sixth slot's turn, for which there must be no power-up, and 4 behind the piece that makes his offscreen bits `$3D0`. -/
structure Pack (D h : Cells) (n : Nat) (pc : UInt16) (x : VS) (tl : Cells) (r : Ram) (c : Plan.Core) : Prop where
  mine : Mine h ∧ Mine D
  sized : Sized c.p.ram
  hold : HoldTo D h r c.p.ram
  near0 : 1 ≤ n → Within 0 c.p.ram
  near1 : 2 ≤ n → Within 1 c.p.ram
  up : n ≤ 2 → c.p.ram 0x1B ≠ 0x2E
  bits : n = 4 → (∃ u ∈ skies, Has u r) → Has unseenV c.p.ram
  here : Here pc 0xF9 x c
  tl : Has tl c.p.ram
  zero : Lane 0 c.p.ram
  one : Lane 1 c.p.ram
  others : Others c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a

variable {pc e : UInt16} {x x' : VS} {tl tl' h D : Cells} {n : Nat}

theorem bits_same {q : Ram} (k : Has unseenV q) (e : ∀ a ∈ still, r' a = q a) : Has unseenV r' := k.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide)

/-- A way that leaves the slots alone. -/
theorem Pack.way {m : Follow} {hints : String} (g : Pack D h n pc x tl r c) (hm : (tailHeld.held.all fun a => m.held.contains a) = true) (pl : plain tl' = true)
    (hp : late.tripOk hints (some (e, [{ extEntry e 0xF9 with x := x', cells := sorted tl' }])) none m [] [{ extEntry pc 0xF9 with x := x, cells := sorted tl }] [] = true) :
    Thru late.spec V c fun c' => Pack D h n e x' tl' r c' ∧ ∀ a ∈ m.held, c'.p.ram a = c.p.ram a :=
  (Surface.way hp g.here g.tl).mono fun c' ⟨h', t, k, s⟩ => by
    have k' {l : List UInt16} (hl : (l.all fun a => tailHeld.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => k a (mem_of hm (mem_of hl ha))
    exact ⟨⟨g.mine, g.sized.same (k' (by native_decide)), g.hold.keep g.mine.1 g.mine.2 (k' (by native_decide)),
      fun z => (g.near0 z).keep (k' (by native_decide)), fun z => (g.near1 z).keep (k' (by native_decide)), fun z => by rw [k' (l := [0x1B]) (by native_decide) _ (by simp)]; exact g.up z,
      fun z y => bits_same (g.bits z y) (k' (by native_decide)), h', t.unsort pl, g.zero.same (k' (by native_decide)), g.one.same (k' (by native_decide)), g.others.same (k' (by native_decide)), fun a ha => (s a ha).trans (g.saved a ha)⟩, k⟩

theorem plains : (plain bodyC && plain (bodyC ++ modeC)) = true ∧ ([0, 1, 2, 3, 4, 5] : List Foe).all (fun k => plain (turnC k ++ modeC)) = true := by native_decide

theorem Pack.next (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) (g : Pack D h n 0xAF08 (.set [k.x]) (turnC k ++ modeC) r c) :
    Thru late.spec V c fun c' => Pack D h n 0xAF05 (.set [(k + 1).x]) (turnC (k + 1) ++ modeC) r c' ∧ ∀ a ∈ allHeld.held, c'.p.ram a = c.p.ram a :=
  g.way (tl' := turnC (k + 1) ++ modeC) (by native_decide) (List.all_eq_true.1 plains.2 _ ((by decide : ∀ k : Foe, k + 1 ∈ ([0, 1, 2, 3, 4, 5] : List Foe)) k)) (List.all_eq_true.1 nexts k hk)

theorem Pack.piece (g : Pack D h n pc x tl r c) (hp : late.tripOk lightR (some (e, [bodyAt e])) none tailHeld [] [{ extEntry pc 0xF9 with x := x, cells := sorted tl }] [] = true) :
    Thru late.spec V c (Pack D h n e .top (bodyC ++ modeC) r) :=
  (g.way (tl' := bodyC ++ modeC) (by native_decide) (Bool.and_eq_true_iff.1 plains.1).2 hp).mono fun _ h => h.1

/-- The same without the mode. -/
theorem Pack.bare (g : Pack D h n pc x tl r c) (hp : late.tripOk lightR (some (e, [bareAt e])) none tailHeld [] [{ extEntry pc 0xF9 with x := x, cells := sorted tl }] [] = true) :
    Thru late.spec V c (Pack D h n e .top bodyC r) :=
  (g.way (tl' := bodyC) (by native_decide) (Bool.and_eq_true_iff.1 plains.1).1 hp).mono fun _ h => h.1

/-- The slots 2 to 4. -/
theorem Pack.rest (hk : k ∈ ([2, 3, 4] : List Foe)) (g : Pack D h n 0xAF05 (.set [k.x]) (turnC k ++ modeC) r c) : Thru late.spec V c (Pack D h n 0xAF08 (.set [k.x]) (turnC k ++ modeC) r) := by
  have go {q : Cells} (hq : q ∈ [offC k, flagC k]) (w : Has q c.p.ram) (f : ∀ r', Has q r' → Has (offC k) r' ∨ Has (flagC k) r') : Thru late.spec V c (Pack D h n 0xAF08 (.set [k.x]) (turnC k ++ modeC) r) := by
    refine (across (List.all_eq_true.1 (List.all_eq_true.1 rests k hk) q hq) (List.all_eq_true.1 (by native_decide : (([2, 3, 4] : List Foe).all fun k => (bothBut k).all (· < 0x800)) = true) k hk)
      (List.mem_singleton.2 rfl) g.here (w.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain rfl : l = q ++ (turnC k ++ modeC) := by simpa [tailCase] using hl
    have sub {l : Foe → List UInt16} (hl : (([2, 3, 4] : List Foe).all fun k => (l k).all fun a => (bothBut k).contains a) = true) : ∀ a ∈ l k, c'.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_ofs hl hk ha)
    refine ⟨g.mine, g.sized.same (sub (l := fun _ => sizes) (by native_decide)), g.hold.keep g.mine.1 g.mine.2 (sub (l := fun _ => still) (by native_decide)),
      fun z => (g.near0 z).keep (sub (l := fun _ => withinCells 0) (by native_decide)), fun z => (g.near1 z).keep (sub (l := fun _ => withinCells 1) (by native_decide)),
      fun z => by rw [sub (l := fun _ => [0x1B]) (by native_decide) _ (by simp)]; exact g.up z, fun z y => bits_same (g.bits z y) (sub (l := fun _ => still) (by native_decide)), h', post.right, g.zero.same (sub (l := fun _ => laneCells 0) (by native_decide)), g.one.same (sub (l := fun _ => laneCells 1) (by native_decide)), ⟨fun j hj => ?_, ?_⟩,
      fun a ha => (sub (l := fun _ => Play.saved) (by native_decide) a ha).trans (g.saved a ha)⟩
    · by_cases e : j = k
      · subst e; exact f _ post.left
      · have m : ∀ a ∈ lookOf j, a ∈ bothBut k := by
          have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => ([2, 3, 4] : List Foe).all fun j =>
            j == k || (lookOf j).all fun a => (bothBut k).contains a) = true) k hk) j hj
          simpa [e] using this
        exact (g.others.rest j hj).imp (·.same fun d hd => same _ (m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf])))
          (·.same fun d hd => same _ (m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf])))
    · have five := sub (l := fun _ => lookOf 5) (by native_decide)
      exact g.others.six.imp (·.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide)) (·.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide))
  rcases g.others.rest k hk with w | w
  · exact go List.mem_cons_self w fun _ => .inl
  · exact go (List.mem_cons_of_mem _ List.mem_cons_self) w fun _ => .inr

/-- The sixth slot. -/
theorem Pack.last (g : Pack D h 2 0xAF05 (.set [(5 : Foe).x]) (turnC 5 ++ modeC) r c) : Thru late.spec V c (Pack D h 3 0xAF08 (.set [(5 : Foe).x]) (turnC 5 ++ modeC) r) := by
  have go {q : Cells} (hq : q ∈ [offC 5, itemC 0x30, itemC 0x31]) (w : Has q c.p.ram) (f : ∀ r', Has q r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (Pack D h 3 0xAF08 (.set [(5 : Foe).x]) (turnC 5 ++ modeC) r) := by
    refine (across (List.all_eq_true.1 sixes q hq) (by native_decide) (List.mem_singleton.2 rfl) g.here (w.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    have post : Has (p ++ (turnC 5 ++ modeC)) c'.p.ram := post
    have sub {l : List UInt16} (hl : (l.all fun a => (bothBut 5).contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_of hl ha)
    refine ⟨g.mine, g.sized.same (sub (by native_decide)), g.hold.keep g.mine.1 g.mine.2 (sub (by native_decide)),
      fun _ => (g.near0 (by decide)).keep (sub (by native_decide)), fun _ => (g.near1 (by decide)).keep (sub (by native_decide)), fun z => absurd z (by decide), fun z => absurd z (by decide), h', post.right, g.zero.same (sub (by native_decide)), g.one.same (sub (by native_decide)), ⟨fun j hj => ?_, ?_⟩, fun a ha => (sub (l := Play.saved) (by native_decide) a ha).trans (g.saved a ha)⟩
    · have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (ks := [2, 3, 4]) (l := lookOf) (m := fun _ => bothBut 5) (by native_decide) hj ha)
      exact (g.others.rest j hj).imp (·.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
        (·.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inl post.left
      · exact f _ post.left
  by_cases w : Has (offC 5) c.p.ram
  · exact go (by simp) w fun _ => .inl
  · have on := six_on g.here.mem w
    have k : (VS.set [0x2E, 0x30, 0x31]).mem (c.p.ram 0x1B) = true := (g.others.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have it (v : UInt8) (e : c.p.ram 0x1B = v) : Has (itemC v) c.p.ram := fun d hd => by
      simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem, e]
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · exact absurd k (g.up (Nat.le_refl _))
    · exact go (by simp) (it _ k) fun _ h => .inr (Hits.item_of (by decide) h)
    · exact go (by simp) (it _ k) fun _ h => .inr (Hits.item_of (by decide) h)

/-! ## His offscreen bits -/

theorem in_later {d : UInt16 × VS} (hd : d ∈ later h) : d ∈ h ∧ d.1 ≠ 0x3D0 := by simpa [later] using hd
theorem later_mine (m : Mine h) : Mine (later h) := fun d hd => m d (in_later hd).1
theorem draw_plain : plain ([] ++ (bodyC ++ modeC)) = true ∧ plain (unseenV ++ (bodyC ++ modeC)) = true := by native_decide

/-- **They are made anew**, `$F0` or more if he is above the screen. -/
theorem Pack.draw (g : Pack downC h 3 0xAF10 .top (bodyC ++ modeC) r c) : Thru late.spec V c (Pack downC (later h) 4 0xAF1C .top (bodyC ++ modeC) r) := by
  have fin {c' : Plan.Core} (h1 : Here 0xAF1C 0xF9 .top c') (tl' : Has (bodyC ++ modeC) c'.p.ram) (k : ∀ a ∈ drawF.held, c'.p.ram a = c.p.ram a) (s : ∀ a ∈ Play.saved, c'.p.ram a = c.p.ram a)
      (b : (∃ u ∈ skies, Has u r) → Has unseenV c'.p.ram) : Pack downC (later h) 4 0xAF1C .top (bodyC ++ modeC) r c' := by
    have e {l : List UInt16} (hl : (l.all fun a => drawF.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => k a (mem_of hl ha)
    have rest : ∀ a ∈ still, a ≠ 0x3D0 → c'.p.ram a = c.p.ram a := fun a ha n => k a ((by decide : ∀ a ∈ still, a ≠ 0x3D0 → a ∈ drawF.held) a ha n)
    refine ⟨⟨later_mine g.mine.1, g.mine.2⟩, g.sized.same (e (by native_decide)), ⟨fun a ha => (e (by native_decide) a ha).trans (g.hold.same a ha), ?_, ?_⟩,
      fun _ => (g.near0 (by decide)).keep (e (by native_decide)), fun _ => (g.near1 (by decide)).keep (e (by native_decide)), fun z => absurd z (by decide), fun _ => b, h1, tl',
      g.zero.same (e (by native_decide)), g.one.same (e (by native_decide)), g.others.same (e (by native_decide)), fun a ha => (s a ha).trans (g.saved a ha)⟩
    · rw [e (l := [0x9F]) (by native_decide) _ (by simp)]; exact g.hold.fall
    · exact g.hold.kind.imp (fun w d hd => by have := in_later hd; rw [rest _ (g.mine.1 d this.1) this.2]; exact w d this.1)
        fun w => w.same fun d hd => rest _ (g.mine.2 d hd) ((by decide : ∀ a ∈ downC.map (·.1), a ≠ 0x3D0) _ (List.mem_map_of_mem hd))
  by_cases sky : ∃ u ∈ skies, Has u r
  · obtain ⟨u, hu, ku⟩ := sky
    have su : ∀ d ∈ u, d.1 ∈ hisS := fun d hd => by
      have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : (skies.all fun u => u.all fun d => hisS.contains d.1) = true) u hu) d hd
      simpa using this
    refine (Surface.way (List.all_eq_true.1 piece_sky u hu) g.here ((ku.same fun d hd => g.hold.same _ (su d hd)).app g.tl)).mono fun c' ⟨h1, t, k, s⟩ => ?_
    have t := t.unsort draw_plain.2
    exact fin h1 t.right k s fun _ => t.left
  · exact (Surface.way piece_draw g.here (Has.app (l := []) (fun _ h => by cases h) g.tl)).mono fun c' ⟨h1, t, k, s⟩ => fin h1 (t.unsort draw_plain.1).right k s fun y => absurd y sky

/-! ## The hammers -/

theorem hurt_did {w : List (UInt16 × UInt16)} {x y : Ram} (d : Did (hurtF w) x y) : Has Hits.outC y ∧ ∀ a, a < 0x800 → inRanges (w.filter (·.1 != 0x9F)) a = false → y a = x a := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨post, same⟩
theorem kill_did {w : List (UInt16 × UInt16)} {x y : Ram} (d : Did (killF w) x y) : Has killC y ∧ ∀ a, a < 0x800 → inRanges w a = false → y a = x a := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨post, same⟩

/-- Hurt or killed: of `l` nothing else changes, and `$9F` stays or is `$FC`. -/
theorem struck {w : List (UInt16 × UInt16)} {l : List UInt16} (h1 : l.all (fun a => decide (a < 0x800) && !inRanges w a) = true)
    (h2 : (0x9F :: l).all (fun a => decide (a < 0x800) && !inRanges (w.filter (·.1 != 0x9F)) a) = true)
    {x y : Ram} (d : Did (hurtF w) x y ∨ Did (killF w) x y) : anyV.mem (y 0x0E) = true ∧ (∀ a ∈ l, y a = x a) ∧ (y 0x9F = x 0x9F ∨ y 0x9F = 0xFC) := by
  rcases d with d | d
  · obtain ⟨o, s⟩ := hurt_did d
    have e {a : UInt16} (ha : a ∈ 0x9F :: l) : y a = x a := by
      have := List.all_eq_true.1 h2 a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact s a this.1 this.2
    exact ⟨VS.sub_sound (by decide : Hits.outV.sub anyV = true) (o (0x0E, Hits.outV) (List.mem_singleton.2 rfl)), fun a ha => e (List.mem_cons_of_mem _ ha), .inl (e List.mem_cons_self)⟩
  · obtain ⟨o, s⟩ := kill_did d
    refine ⟨VS.sub_sound (by decide : (VS.set [0xB]).sub anyV = true) (o (0x0E, .set [0xB]) (by simp [killC])), fun a ha => ?_, .inr (by simpa [VS.mem] using o (0x9F, .set [0xFC]) (by simp [killC]))⟩
    have := List.all_eq_true.1 h1 a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact s a this.1 this.2

theorem later_down : later downC = downC := by simp [later, downC]
theorem misc_plain : kinds.all (fun h => plain ((bodyC ++ modeC) ++ later h)) = true := by native_decide

theorem Pack.misc (hh : h ∈ kinds) (g : Pack downC (later h) 4 0xAF29 .top (bodyC ++ modeC) r c) : Thru late.spec V c (Pack downC (later h) 4 0xAF2C .top (bodyC ++ modeC) r) := by
  have go {q : Cls} (hq : q ∈ ([.off, .live, .dead] : List Cls)) (hs : Has (stateOf q) c.p.ram)
      (f : ∀ r', Has (stateOf q) r' → (∀ a ∈ miscHeld, r' a = c.p.ram a) → Lane 0 r' ∧ (Has (rowOn 0 rowHeight) r' → Has (rowOn 0 rowHeight) c.p.ram)) : Thru late.spec V c (Pack downC (later h) 4 0xAF2C .top (bodyC ++ modeC) r) := by
    have hl : ∀ d ∈ stateOf q, d.1 = 0x1E := by
      have : ((stateOf q).all fun d => d.1 == 0x1E) = true := by cases q <;> decide
      exact fun d hd => by simpa using List.all_eq_true.1 this d hd
    obtain ⟨k, hk, ek, kk⟩ : ∃ k ∈ kinds, (later k = later h ∨ later k = downC) ∧ Has (later k) c.p.ram :=
      g.hold.kind.elim (fun w => ⟨h, hh, .inl rfl, w⟩) fun w => ⟨downC, down_kind, .inr later_down, by rw [later_down]; exact w⟩
    let I : Ram → Prop := fun x => Has (stateOf q ++ modeC) x ∧ (∀ a ∈ miscHeld, x a = c.p.ram a) ∧ (x 0x9F = c.p.ram 0x9F ∨ x 0x9F = 0xFC)
    have st {x y : Ram} (s : (miscF (stateOf q)).Still x y) (h : I x) : I y :=
      ⟨fun d hd => (s.2 d (List.mem_append_right _ ((List.mem_append.1 hd).elim (List.mem_append_right _) (List.mem_append_left _)))).elim (fun e => by rw [e]; exact h.1 d hd) id,
        fun a ha => (s.1 a ha).trans (h.2.1 a ha), (s.2 (0x9F, .set [0xFC]) (List.mem_append_left _ (List.mem_singleton.2 rfl))).elim (fun e => by rw [e]; exact h.2.2) fun e => .inr (by simpa [VS.mem] using e)⟩
    have js : ∀ j ∈ miscJs (stateOf q), j.2.2 = miscF (stateOf q) ∧ (∀ x, j.2.1.need x) ∧ ∀ x y, j.2.1.eff x y → Did (hurtF Hits.outW3) x y ∨ Did (killF Hits.outW3) x y := by
      intro j hj
      simp only [miscJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨rfl, fun _ => True.intro, fun _ _ h => .inl h⟩ | exact ⟨rfl, fun _ => True.intro, fun _ _ h => .inr h⟩
    refine (Area.trip late_limits (Area.routine late_loader) (miscJs (stateOf q)) _ _ _ _ (List.all_eq_true.1 (List.all_eq_true.1 piece_misc q hq) k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
      (g.here.fit (hs.app (g.tl.app kk)).sort) (Needs2.trivial (fun j hj => (js j hj).2.1) _)).mono ?_
    intro c' T
    cases T with
    | done _ _ _ _ _ t => exact (t.not_whole fun s hs => by
        simp only [effs2, miscJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp).elim
    | fit b eq box same t =>
      obtain rfl := Option.some.inj eq
      obtain ⟨y, hy, ft⟩ := box
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2⟩ := Here.of_fit ft
      have key := Trip.inv I (fun m' hm x y s => by
          have : m' = miscF (stateOf q) := by
            rcases List.mem_cons.1 hm with h | h
            · exact h
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
              exact (js j hj).1
          subst this; exact st s)
        (fun s hs x y ef h => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
          obtain ⟨k1, k2, k3⟩ := struck (l := 0x1E :: miscHeld) (by native_decide) (by native_decide) ((js j hj).2.2 x y ef)
          refine ⟨Has.app (h.1.left.same fun d hd => by rw [hl d hd]; exact k2 _ List.mem_cons_self) fun d hd => by rw [List.mem_singleton.1 hd]; exact k1, fun a ha => (k2 a (List.mem_cons_of_mem _ ha)).trans (h.2.1 a ha), ?_⟩
          exact k3.elim (fun e => by rw [e]; exact h.2.2) .inr) t ⟨hs.app g.tl.right, fun _ _ => rfl, .inl rfl⟩
      have e {l : List UInt16} (hl : (l.all fun a => miscHeld.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => key.2.1 a (mem_of hl ha)
      obtain ⟨k2, hk2, e2, e3⟩ : ∃ k2 ∈ kinds, k' = later k2 ∧ (later k2 = later h ∨ later k2 = downC) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with e | e
        · exact ⟨k, hk, e, ek⟩
        · exact ⟨downC, down_kind, by rw [e, later_down], .inr later_down⟩
      subst e2
      have w := h2.unsort (List.all_eq_true.1 misc_plain k2 hk2)
      have F := f _ key.1.left key.2.1
      refine ⟨g.mine, g.sized.same (e (by native_decide)), ⟨fun a ha => (e (by native_decide) a ha).trans (g.hold.same a ha), ?_, e3.imp (fun x => by rw [← x]; exact w.right) fun x => by rw [← x]; exact w.right⟩,
        fun _ => (g.near0 (by decide)).same F.2 (e (l := [Foe.page 0]) (by native_decide) _ (by simp)) (e (l := [Foe.pixel 0]) (by native_decide) _ (by simp)) (e (by native_decide)),
        fun _ => (g.near1 (by decide)).keep (e (by native_decide)), fun z => absurd z (by decide), fun z y => (g.bits z y).same fun d hd => by rw [List.mem_singleton.1 hd]; exact e (l := [0x3D0]) (by native_decide) _ (by simp),
        h1, w.left, F.1, g.one.same (e (by native_decide)), g.others.same (e (by native_decide)), fun a ha => (same a ha).trans (g.saved a ha)⟩
      exact key.2.2.elim (fun e => by rw [e]; exact g.hold.fall) .inr
  have m : ∀ a ∈ laneCells 0, a ≠ 0x1E → a ∈ miscHeld := by decide
  obtain ⟨q, w⟩ := g.zero
  have keep (q' : Cls) {r' : Ram} (e : ∀ a ∈ miscHeld, r' a = c.p.ram a) (w : Has (laneC 0 q') c.p.ram) (s : ∀ d ∈ laneC 0 q', d.1 = 0x1E → d.2.mem (r' d.1) = true) :
      Lane 0 r' ∧ (Has (rowOn 0 rowHeight) r' → Has (rowOn 0 rowHeight) c.p.ram) := by
    have l : Has (laneC 0 q') r' := fun d hd => by
      by_cases h : d.1 = 0x1E
      · exact s d hd h
      · rw [e _ (m _ (laneC_cells 0 q' d hd) h)]; exact w d hd
    refine ⟨⟨q', l⟩, fun g => ?_⟩
    by_cases n : q' = .live
    · subst n; exact w
    · exact absurd g (lane_apart n l)
  cases q with
  | off => exact go (q := .off) (by simp) (fun _ h => nomatch h) fun r' _ e => keep .off e w fun d hd h => absurd h ((by decide : ∀ a ∈ (laneC 0 .off).map (·.1), a ≠ 0x1E) _ (List.mem_map_of_mem hd))
  | flag => exact go (q := .off) (by simp) (fun _ h => nomatch h) fun r' _ e => keep .flag e w fun d hd h => absurd h ((by decide : ∀ a ∈ (laneC 0 .flag).map (·.1), a ≠ 0x1E) _ (List.mem_map_of_mem hd))
  | dead =>
    refine go (q := .dead) (by simp) (fun d hd => ?_) fun r' s e => keep .dead e w fun d hd h => ?_
    · rw [List.mem_singleton.1 hd]; exact w (Foe.state 0, _) (by simp [laneC, deadFoe])
    · have : d ∈ stateOf .dead := by
        simp only [laneC, deadFoe, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> first | exact List.mem_singleton.2 rfl | exact absurd h (by decide)
      exact s d this
  | live =>
    refine go (q := .live) (by simp) (fun d hd => ?_) fun r' s e => keep .live e w fun d hd h => ?_
    · rw [List.mem_singleton.1 hd]; exact w (Foe.state 0, _) (by simp [laneC, rowOn])
    · have : d ∈ stateOf .live := by
        simp only [laneC, rowOn, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact List.mem_singleton.2 rfl | exact absurd h (by decide)
      exact s d this

/-! ## The flag's routine and the timer -/

theorem done_mine : Mine doneC := fun d hd => by rw [List.mem_singleton.1 hd]; decide

/-- The flag's routine may set `$0E` = 5. -/
theorem Pack.flag (hq : h ∈ [] :: quiets) (g : Pack downC (later h) 4 0xAF32 .top (bodyC ++ modeC) r c) : Thru late.spec V c (Pack doneC (later h) 4 0xAF35 .top bodyC r) := by
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ piece_flag (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort) trivial).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨h1, h2⟩ := Here.of_fit f
  have k : ∀ a ∈ flagF.held, c'.p.ram a = c.p.ram a := t.2.1
  have e {l : List UInt16} (hl : (l.all fun a => flagF.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => k a (mem_of hl ha)
  have lh : ∀ d ∈ later h, d.1 ∈ flagF.held := by
    have := List.all_eq_true.1 (by native_decide : (([] :: quiets).all fun h => (later h).all fun d => flagF.held.contains d.1) = true) h hq
    exact fun d hd => by simpa using List.all_eq_true.1 this d hd
  refine ⟨⟨g.mine.1, done_mine⟩, g.sized.same (e (by native_decide)), ⟨fun a ha => (e (by native_decide) a ha).trans (g.hold.same a ha), by rw [e (l := [0x9F]) (by native_decide) _ (by simp)]; exact g.hold.fall, ?_⟩,
    fun _ => (g.near0 (by decide)).keep (e (by native_decide)), fun _ => (g.near1 (by decide)).keep (e (by native_decide)), fun z => absurd z (by decide), fun z y => (g.bits z y).same fun d hd => by rw [List.mem_singleton.1 hd]; exact e (l := [0x3D0]) (by native_decide) _ (by simp),
    h1, h2.unsort (Bool.and_eq_true_iff.1 plains.1).1, g.zero.same (e (by native_decide)), g.one.same (e (by native_decide)), g.others.same (e (by native_decide)), fun a ha => (s a ha).trans (g.saved a ha)⟩
  refine g.hold.kind.imp (fun w => w.same fun d hd => k _ (lh d hd)) fun w d hd => ?_
  rw [List.mem_singleton.1 hd]
  have b : c.p.ram 0x0E = 0xB := by simpa [VS.mem] using w (0x0E, .set [0xB]) (by simp [downC])
  rcases t.2.2 (0x0E, .set [5]) (List.mem_singleton.2 rfl) with x | x
  · show (VS.set [5, 0xB]).mem (c'.p.ram 0x0E) = true
    rw [x, b]; decide
  · exact VS.sub_sound (by decide : (VS.set [5]).sub (.set [5, 0xB]) = true) x

theorem timer_plain : ends.all (fun h => plain (bodyC ++ h)) = true := by native_decide

/-- The game timer may kill him. -/
theorem Pack.timer (hq : h ∈ [] :: quiets) (g : Pack doneC (later h) 4 0xAF35 .top bodyC r c) : Thru late.spec V c (Pack doneC (later h) 4 0xAF38 .top bodyC r) := by
  have de : doneC ∈ ends := List.mem_cons_self
  have he : later h ∈ ends := List.mem_cons_of_mem _ (List.mem_map_of_mem hq)
  obtain ⟨k, hk, ek, kk⟩ : ∃ k ∈ ends, (k = later h ∨ k = doneC) ∧ Has k c.p.ram := g.hold.kind.elim (fun w => ⟨_, he, .inl rfl, w⟩) fun w => ⟨_, de, .inr rfl, w⟩
  let I : Ram → Prop := fun x => (∀ a ∈ timerF.held, x a = c.p.ram a) ∧ (x 0x9F = c.p.ram 0x9F ∨ x 0x9F = 0xFC)
  have st {x y : Ram} (s : timerF.Still x y) (h : I x) : I y :=
    ⟨fun a ha => (s.1 a ha).trans (h.1 a ha), (s.2 (0x9F, .set [0xFC]) (List.mem_singleton.2 rfl)).elim (fun e => by rw [e]; exact h.2) fun e => .inr (by simpa [VS.mem] using e)⟩
  have js : ∀ j ∈ timerJs, j.2.2 = timerF ∧ (∀ x, j.2.1.need x) ∧ ∀ x y, j.2.1.eff x y → Did (hurtF Hits.outW) x y ∨ Did (killF Hits.outW) x y := by
    intro j hj
    simp only [timerJs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨rfl, fun _ => True.intro, fun _ _ h => .inl h⟩
    · exact ⟨rfl, fun _ => True.intro, fun _ _ h => .inr h⟩
  refine (Area.trip late_limits (Area.routine late_loader) timerJs _ _ _ _ (List.all_eq_true.1 piece_timer k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (g.here.fit (g.tl.app kk).sort) (Needs2.trivial (fun j hj => (js j hj).2.1) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole fun s hs => by
      simp only [effs2, timerJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, ft⟩ := box
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := Here.of_fit ft
    have key := Trip.inv I (fun m' hm x y s => by
        have : m' = timerF := by
          rcases List.mem_cons.1 hm with h | h
          · exact h
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
            exact (js j hj).1
        subst this; exact st s)
      (fun s hs x y ef h => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
        obtain ⟨_, k2, k3⟩ := struck (l := timerF.held) (by native_decide) (by native_decide) ((js j hj).2.2 x y ef)
        exact ⟨fun a ha => (k2 a ha).trans (h.1 a ha), k3.elim (fun e => by rw [e]; exact h.2) .inr⟩) t ⟨fun _ _ => rfl, .inl rfl⟩
    have e {l : List UInt16} (hl : (l.all fun a => timerF.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => key.1 a (mem_of hl ha)
    have m : k' ∈ ends ∧ (k' = later h ∨ k' = doneC) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with e | e
      · rw [e]; exact ⟨hk, ek⟩
      · rw [e]; exact ⟨de, .inr rfl⟩
    have w := h2.unsort (List.all_eq_true.1 timer_plain k' m.1)
    refine ⟨g.mine, g.sized.same (e (by native_decide)), ⟨fun a ha => (e (by native_decide) a ha).trans (g.hold.same a ha), ?_, m.2.imp (fun x => by rw [← x]; exact w.right) fun x => by rw [← x]; exact w.right⟩,
      fun _ => (g.near0 (by decide)).keep (e (by native_decide)), fun _ => (g.near1 (by decide)).keep (e (by native_decide)), fun z => absurd z (by decide), fun z y => (g.bits z y).same fun d hd => by rw [List.mem_singleton.1 hd]; exact e (l := [0x3D0]) (by native_decide) _ (by simp),
      h1, w.left, g.zero.same (e (by native_decide)), g.one.same (e (by native_decide)), g.others.same (e (by native_decide)), fun a ha => (same a ha).trans (g.saved a ha)⟩
    exact key.2.elim (fun e => by rw [e]; exact g.hold.fall) .inr

/-! ## The end, with the loader -/

/-- The loader leaves a slot alone, or puts the star flag into it. -/
theorem loaded_lane {j : Foe} (hj : j ∈ ([0, 1] : List Foe)) {x y : Ram} (d : Did lateFams x y) (h : Lane j x) : Lane j y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  have rst {w : List (UInt16 × UInt16)} (hw : (([0, 1] : List Foe).all fun j => (laneCells j).all fun a => decide (a < 0x800) && !inRanges w a) = true)
      (s : ∀ a, a < 0x800 → inRanges w a = false → y a = x a) : ∀ a ∈ laneCells j, y a = x a := clear_of s (List.all_eq_true.1 hw j hj)
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · exact h.same (rst (by native_decide) same)
  · exact h.same (rst (by native_decide) same)
  · exact h.same (rst (by native_decide) same)
  · obtain rfl := List.mem_singleton.1 hq
    by_cases e : j = k
    · subst e
      have new : Has (starNew j) y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Has.right post
      refine ⟨.flag, fun d hd => ?_⟩
      simp only [laneC, flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact new (onOf j, .set [1]) (by simp [starNew])
      · exact new (idOf j, .set [0x31]) (by simp [starNew])
    · refine h.same (clear_of same ?_)
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => ([0, 1] : List Foe).all fun j => [()].all fun _ => j == k ||
          (laneCells j).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j hj) () (by simp)
      have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
      rw [f]; simpa [e] using this

/-- What both slots are in. -/
def Both (r : Ram) : Prop := Lane 0 r ∧ Lane 1 r

/-- **What the second half of a frame does**: both slots are in their lanes; his height is as it was and his speed as it was or `$FC`; `h` holds still, or he is dying or has slid down the pole; and
above the screen the bits in `$3D0` say so. No goomba in its row is far right of the screen (`Within`). -/
structure Halved (h : Cells) (r r' : Ram) : Prop where
  both : Both r'
  sized : Sized r'
  near : Within 0 r' ∧ Within 1 r'
  hold : HoldTo doneC (later h) r r'
  bits : (∃ u ∈ skies, Has u r) → Has unseenV r'

/-- The loader leaves his cells and the sizes alone. -/
theorem loaded_still {x y : Ram} (d : Did lateFams x y) : ∀ a ∈ still ++ sizes, y a = x a := by
  obtain ⟨F, hF, q, hq, pre, _, same⟩ := d
  have hw := List.all_eq_true.1 (by native_decide : allSlots.all (fun k => (still ++ sizes).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true)
  have hw0 : ((still ++ sizes).all fun a => decide (a < 0x800) && !inRanges lateWrites a) = true := by native_decide
  have go {w : List (UInt16 × UInt16)} (hw : ((still ++ sizes).all fun a => decide (a < 0x800) && !inRanges w a) = true) (s : ∀ a, a < 0x800 → inRanges w a = false → y a = x a) :
      ∀ a ∈ still ++ sizes, y a = x a := clear_of s hw
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · exact go (hw 5 (List.mem_finRange _)) same
  · exact go (hw 5 (List.mem_finRange _)) same
  · exact go hw0 same
  · exact go (hw k (List.mem_finRange k)) same

/-- A slot that gets the star flag is not in its row. -/
theorem loaded_within {j : Foe} (hj : j ∈ ([0, 1] : List Foe)) {x y : Ram} (d : Did lateFams x y) (h : Within j x) : Within j y := by
  have ed := loaded_still d
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  have rst {w : List (UInt16 × UInt16)} (hw : (([0, 1] : List Foe).all fun j => (withinCells j).all fun a => decide (a < 0x800) && !inRanges w a) = true)
      (s : ∀ a, a < 0x800 → inRanges w a = false → y a = x a) : ∀ a ∈ withinCells j, y a = x a := clear_of s (List.all_eq_true.1 hw j hj)
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · exact h.keep (rst (by native_decide) same)
  · exact h.keep (rst (by native_decide) same)
  · exact h.keep (rst (by native_decide) same)
  · obtain rfl := List.mem_singleton.1 hq
    by_cases e : j = k
    · subst e
      have new : Has (starNew j) y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Has.right post
      refine .none (lane_apart (q := .flag) (by decide) fun d hd => ?_)
      simp only [laneC, flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact new (onOf j, .set [1]) (by simp [starNew])
      · exact new (idOf j, .set [0x31]) (by simp [starNew])
    · refine h.keep (clear_of same ?_)
      have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => ([0, 1] : List Foe).all fun j => j == k ||
          (withinCells j).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j hj
      have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
      rw [f]; simpa [e] using this

theorem Pack.finish (g : Pack doneC (later h) 4 0xAF67 .top bodyC r c) : Thru late.spec V c (late.Ran (Halved h) r) := by
  let I : Ram → Prop := fun x => (Both x ∧ Others x) ∧ (∀ a ∈ still ++ sizes, x a = c.p.ram a) ∧ Within 0 x ∧ Within 1 x
  have Q0 : I c.p.ram := ⟨⟨⟨g.zero, g.one⟩, g.others⟩, fun _ _ => rfl, g.near0 (by decide), g.near1 (by decide)⟩
  have sl {x y : Ram} (s : tailHeld.Still x y) (q : I x) : I y := by
    have e {l : List UInt16} (hl : (l.all fun a => tailHeld.held.contains a) = true) : ∀ a ∈ l, y a = x a := fun a ha => s.1 a (mem_of hl ha)
    exact ⟨⟨⟨q.1.1.1.same (e (by native_decide)), q.1.1.2.same (e (by native_decide))⟩, q.1.2.same (e (by native_decide))⟩, fun a ha => (e (by native_decide) a ha).trans (q.2.1 a ha), q.2.2.1.keep (e (by native_decide)), q.2.2.2.keep (e (by native_decide))⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : I x) : I y :=
    ⟨⟨⟨loaded_lane (by decide) d q.1.1.1, loaded_lane (by decide) d q.1.1.2⟩, ((herd_of q.1.1.1 q.1.1.2 q.1.2).loaded d).others⟩, fun a ha => (loaded_still d a ha).trans (q.2.1 a ha), loaded_within (by decide) d q.2.2.1, loaded_within (by decide) d q.2.2.2⟩
  refine (Area.trip late_limits (Area.routine late_loader) endJs _ _ _ _ piece_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (g.here.fit g.tl.sort)
    (Needs2.inv I (fun m' hm x y s => by
        have : m' = tailHeld := by simpa [endJs] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.2.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    have w := Trip.inv I (fun m' hm x y s => by
        have : m' = tailHeld := by simpa [endJs, effs2] using hm
        subst this; exact sl s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, tailHeld) := by simpa [endJs, effs2] using hj
        subst hj; exact ld ef k) t' Q0
    have e1 : ∀ a ∈ still, c5.p.ram a = c.p.ram a := fun a ha => w.2.1 a (List.mem_append_left _ ha)
    exact ⟨a, b, d, e, fun i hi => (s' i hi).trans (g.saved i hi), w.1.1, g.sized.same fun a ha => w.2.1 a (List.mem_append_right _ ha), w.2.2, g.hold.keep g.mine.1 g.mine.2 e1, fun y => bits_same (g.bits rfl y) e1⟩
  | fit l e => cases e

/-! ## The fireballs -/

theorem fire_all (p q : Cls) : fireOk p q = true := by
  cases p
  · exact List.all_eq_true.1 (List.all_eq_true.1 fires0 _ (by simp)) q q.mem_all
  · exact List.all_eq_true.1 (List.all_eq_true.1 fires0 _ (by simp)) q q.mem_all
  · exact List.all_eq_true.1 fires2 q q.mem_all
  · exact List.all_eq_true.1 fires1 q q.mem_all

/-- **The fireballs** take a goomba out of its row, or leave it there. -/
theorem fire_lanes (h : Here 0xAEF6 0xF9 .top c) (t : Has (bodyC ++ modeC) c.p.ram) (h0 : Lane 0 c.p.ram) (h1 : Lane 1 c.p.ram) (o : Others c.p.ram)
    (sz : Sized c.p.ram) (nu : c.p.ram 0x1B ≠ 0x2E) {k : Cells} (hk : k ∈ kinds) (G : Has k c.p.ram) :
    Thru late.spec V c fun c' => Pack downC k 0 0xAF01 .top (bodyC ++ modeC) c.p.ram c' ∧ (∀ a ∈ fireKeeps, c'.p.ram a = c.p.ram a) ∧
      (Has (rowOn 0 rowHeight) c'.p.ram → Has (rowOn 0 rowHeight) c.p.ram) ∧ (Has (rowOn 1 rowHeight) c'.p.ram → Has (rowOn 1 rowHeight) c.p.ram) := by
  have was {k : Foe} {p p' : Cls} (hit : p' ∈ p.hit) (hp : Has (laneC k p) c.p.ram) {r' : Ram} (h : Has (laneC k p') r') (g : Has (rowOn k rowHeight) r') : Has (rowOn k rowHeight) c.p.ram := by
    have e : p' = .live := Classical.byContradiction fun n => lane_apart n h g
    subst e
    have : p = .live := by cases p <;> simp_all [Cls.hit]
    subst this; exact hp
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  refine (across (fire_all p q) (by native_decide) (List.mem_singleton.2 rfl) h ((hp.app hq).app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨p', hp', hl'⟩ := List.mem_flatMap.1 hl'
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl'
  have post : Has ((laneC 0 p' ++ laneC 1 q') ++ (bodyC ++ modeC)) c'.p.ram := post
  have e : ∀ a ∈ still, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_of (by native_decide) ha)
  exact ⟨⟨⟨kind_cells hk, kind_cells down_kind⟩, sz.same fun a ha => same a (mem_of (by native_decide) ha), (HoldTo.start G).keep (kind_cells hk) (kind_cells down_kind) e,
      fun z => absurd z (by decide), fun z => absurd z (by decide), fun _ => by rw [same 0x1B (by native_decide)]; exact nu, fun z => absurd z (by decide), h', post.right, ⟨p', post.left.left⟩, ⟨q', post.left.right⟩, o.same fun a ha => same a (mem_of (by native_decide) ha), fun a ha => same a (mem_of (by native_decide) ha)⟩, same,
    was hp' hp post.left.left, was hq' hq post.left.right⟩

/-! ## All of it -/

theorem row_held {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : ∀ d ∈ rowOn k rowHeight, d.1 ∈ allHeld.held := fun d hd =>
  mem_ofs (l := fun k => (rowOn k rowHeight).map (·.1)) (m := fun _ => allHeld.held) (by native_decide) hk (List.mem_map_of_mem hd)
theorem row_one : ∀ d ∈ rowOn 1 rowHeight, d.1 ∈ [Foe.top 1, Foe.sheet 1] ++ wholeOf 1 := fun d hd =>
  mem_of (l := (rowOn 1 rowHeight).map (·.1)) (by native_decide) (List.mem_map_of_mem hd)

/-- **From the enemies to the end of the frame.** -/
theorem half_lanes (h0 : Here 0xAEF6 0xF9 .top c) (t : Has (bodyC ++ modeC) c.p.ram) (l0 : Lane 0 c.p.ram) (l1 : Lane 1 c.p.ram) (o : Others c.p.ram) (s : Soled c.p.ram)
    (z0 : Close 0 c.p.ram) (z1 : Close 1 c.p.ram) (sz : Sized c.p.ram) (nu : c.p.ram 0x1B ≠ 0x2E) (hq : h ∈ [] :: quiets) (G : Has h c.p.ram) :
    Thru late.spec V c (late.Ran (Halved h) c.p.ram) := by
  have hh : h ∈ kinds := (List.mem_cons.1 hq).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  refine (fire_lanes h0 t l0 l1 o sz nu hh G).bind fun c1 ⟨g1, e1, on0, on1⟩ => ?_
  refine (g1.way (tl' := turnC 0 ++ modeC) (by native_decide) (List.all_eq_true.1 plains.2 0 (by decide)) firsts).bind fun c2 ⟨g2, e2⟩ => ?_
  have e {l : List UInt16} (hl : (l.all fun a => fireKeeps.contains a && allHeld.held.contains a) = true) : ∀ a ∈ l, c2.p.ram a = c.p.ram a := fun a ha => by
    have := List.all_eq_true.1 hl a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact (e2 a this.2).trans (e1 a this.1)
  have p := e (l := placeOf 0 ++ placeOf 1) (by native_decide)
  have s2 : Soled c2.p.ram := s.same (e (by native_decide))
  obtain ⟨k2, hk2, x2, G2⟩ := HoldTo.now g2.hold hh
  refine (turn0 g2.here g2.tl g2.zero s2 (z0.same (fun g => on0 (g.same fun d hd => (e2 _ (row_held (by decide) d hd)).symm)) (p _ (by decide)) (p _ (by decide)) (e (by native_decide))) g2.sized hk2 G2).bind fun c3 ⟨g3, w3, s3⟩ => ?_
  have G3 : Pack downC h 1 0xAF08 (.set [(0 : Foe).x]) (turnC 0 ++ modeC) c.p.ram c3 := ⟨g2.mine, g3.sized, g2.hold.step x2 g3.hold, fun _ => g3.near, fun z => absurd z (by decide),
    fun _ => by rw [g3.looks 0x1B (by decide)]; exact g2.up (by decide), fun z => absurd z (by decide),
    g3.here, g3.tl, g3.lane, g2.one.same fun a ha => w3 a (mem_of (by native_decide) ha), g2.others.same g3.looks, fun a ha => (g3.saved a ha).trans (g2.saved a ha)⟩
  refine (G3.next (k := 0) (by decide)).bind fun c4 ⟨g4, e4⟩ => ?_
  have p4 (a : UInt16) (ha : a ∈ [Foe.page 1, Foe.pixel 1]) : c4.p.ram a = c.p.ram a :=
    (e4 a (mem_of (by native_decide) ha)).trans ((w3 a (mem_of (by native_decide) ha)).trans (p a (mem_of (by native_decide) ha)))
  have r4 : ∀ a ∈ rowEleven, c4.p.ram a = c.p.ram a := fun a ha => (e4 a (mem_of (by native_decide) ha)).trans ((s3 a ha).trans (e (l := rowEleven) (by native_decide) a ha))
  have z4 : Close 1 c4.p.ram := z1.same (fun g => on1 (g.same fun d hd => ((e4 _ (row_held (by decide) d hd)).trans ((w3 _ (row_one d hd)).trans (e2 _ (row_held (by decide) d hd)))).symm))
    (p4 _ (by simp)) (p4 _ (by simp)) fun a ha => r4 a ((by decide : ∀ a ∈ newFloor, a ∈ rowEleven) a ha)
  have s4 : Soled c4.p.ram := s.same r4
  obtain ⟨k4, hk4, x4, G4⟩ := HoldTo.now g4.hold hh
  refine (turn1 g4.here g4.tl g4.one (z4.floored s4) g4.zero g4.sized hk4 G4).bind fun c5 ⟨g5, w5, v5⟩ => ?_
  have G5 : Pack downC h 2 0xAF08 (.set [(1 : Foe).x]) (turnC 1 ++ modeC) c.p.ram c5 := ⟨g4.mine, g5.sized, g4.hold.step x4 g5.hold, fun _ => v5 (g4.near0 (by decide)), fun _ => g5.near,
    fun _ => by rw [g5.looks 0x1B (by decide)]; exact g4.up (by decide), fun z => absurd z (by decide),
    g5.here, g5.tl, w5, g5.lane, g4.others.same g5.looks, fun a ha => (g5.saved a ha).trans (g4.saved a ha)⟩
  refine (G5.next (k := 1) (by decide)).bind fun c6 ⟨g6, _⟩ => ?_
  refine (g6.rest (k := 2) (by decide)).bind fun c7 g7 => (g7.next (k := 2) (by decide)).bind fun c8 ⟨g8, _⟩ => ?_
  refine (g8.rest (k := 3) (by decide)).bind fun c9 g9 => (g9.next (k := 3) (by decide)).bind fun c10 ⟨g10, _⟩ => ?_
  refine (g10.rest (k := 4) (by decide)).bind fun c11 g11 => (g11.next (k := 4) (by decide)).bind fun c12 ⟨g12, _⟩ => ?_
  refine (g12.last).bind fun d0 p0 => (p0.piece piece_floatey).bind fun d1 p1 => p1.draw.bind fun d2 p2 => (p2.piece piece_blocks).bind fun d3 p3 => ?_
  exact (p3.misc hh).bind fun d4 p4 => (p4.piece piece_whirl).bind fun d5 p5 => (p5.flag hq).bind fun d6 p6 => (p6.timer hq).bind fun d7 p7 =>
    (p7.bare piece_colour).bind fun d8 p8 => p8.finish

#print axioms half_lanes
end Smb.Level.Surface.Lanes

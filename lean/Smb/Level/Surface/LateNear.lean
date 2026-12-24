import Smb.Level.Surface.LateNearChecks
import Smb.Level.Surface.LateBoxes
import Smb.Level.Surface.LatePath
import Smb.Level.Surface.LateTurnRun1
import Smb.Level.Surface.LateOwnRun
import Smb.Routine.EnemyPlace

/-!
# A live goomba's turn leaves Mario alone

`beside`: slot 0 or 1 holds a live goomba, and Mario stands 14 pixels or more to its right. From `$C8E0`, where its turn begins, to `$C8FA`, behind the
collision call, no cell of his changes. `Stands` has all that is asked of him and of the screen; `Herd.beside` puts the herd in: from pixel 3006 on
he is far enough for the first 400 movements.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Routine Smb.Routine.EnemyBox

/-- The screen's left edge. -/
def edge16 (r : Ram) : UInt16 := at16 (r 0x71A) (r 0x71C)

/-- **What is asked of Mario and the screen.** His box was made for the place `m`, before the collisions with the level. -/
structure Stands (r : Ram) (m : UInt16) : Prop where
  box : HisBox r m (edge16 r)
  /-- The screen condition: `m` is at most 239 pixels from the left edge. -/
  seen : edge16 r ≤ m ∧ m - edge16 r ≤ 239
  /-- The wall: since his box was made he was pushed to the right by one pixel at most. -/
  wall : at16 (r 0x6D) (r 0x86) ≤ m + 1
  /-- The right edge belongs to the left one. -/
  right : at16 (r 0x71B) (r 0x71D) = edge16 r + 255
  /-- Far from the end of the 16 bits; the level ends at pixel 3400. -/
  level : m < 0x4000

/-! ## Runs with a value from the plain machine -/

/-- `Area.did`, with the end still among the counters not visited before, so that a value can be read off there. -/
theorem did_at {hints : String} {x : VS} {pc end_ : UInt16} {s : UInt8} {fam : List Family}
    (hp : late.familiesOk hints x pc end_ s fam = true) {F : Family} (hF : F ∈ fam) {q : Case} (hq : q ∈ F.cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : late.Mem c.p.ram) :
    Thru late.spec (end_ :: V) c fun c' => late.Across end_ s F.writes c.p.ram c' ∧ x.mem c'.p.regs.x = true ∧ ∃ l ∈ q.posts, Has l c'.p.ram := by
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
  have hold : Holds (fun _ => true) late.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l, hl', h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩, VS.sub_sound h4 hh.x,
      l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

set_option maxRecDepth 100000 in
/-- A stretch of the turn, with what the plain machine says of its end. -/
theorem worked {hints : String} {k : Foe} {pc e : UInt16} {kept : List UInt16} (hp : plainOk hints k pc e kept [] [[]] = true)
    (low : kept.all (· < 0x800) = true) {c : Plan.Core} (h : Here pc 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) {F : Nat} {Z : Plain → Prop}
    (v : ((CPU.runTo (σ := Plain) e F).run c.p).2.regs.pc = e ∧ ((CPU.runTo (σ := Plain) e F).run c.p).2.bad = false ∧
      Z ((CPU.runTo (σ := Plain) e F).run c.p).2) :
    Thru late.spec V c fun c' => Here e 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ (∀ a ∈ kept, c'.p.ram a = c.p.ram a) ∧ Z c'.p := by
  have hF : (⟨allBut kept, [tailCase (missTail k) [] [[]]]⟩ : Family) ∈ famOf kept [tailCase (missTail k) [] [[]]] := by unfold famOf; exact List.mem_cons_self
  have run := did_at hp hF (List.mem_singleton.2 rfl) h.here h.flags h.x (show Has (sorted ([] ++ missTail k)) c.p.ram from t.sort) h.mem
  refine ((run.value (b := e) List.mem_cons_self (fun _ a => a.1.here.pc) ⟨_, rfl, v⟩).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, hx, l, hl, post⟩, z⟩
  obtain ⟨l', _, rfl⟩ := List.mem_map.1 hl
  exact ⟨⟨a.here, a.flags, a.mem, hx⟩, post.right, fun i hi => a.same i (of_decide_eq_true (List.all_eq_true.1 low i hi)) (allBut_kept hi), z⟩

theorem x_idx {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) (r : Ram) : objPage r (k.x + 1) = r k.page ∧ objX r (k.x + 1) = r k.pixel := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem near_rom : (codeMatches (fun a => Slice.rom (a + 0x8000)) 0x48E5 bitsCall && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71AF enemyBitsCode &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71BA addBitsCode && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71E3 xOffscreenBitsData &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x71F3 getXOffscreenBitsCode && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x722B yOffscreenBitsData &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7234 getYOffscreenBitsCode && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x726D dividePDiffCode &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x48E8 placeCall && codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7152 enemyPlaceCode &&
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7165 addPlaceCode) = true := by native_decide

set_option maxRecDepth 100000 in
/-- The offscreen bits, on the plain machine. -/
theorem foe_bits {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8E5 0xF7 (.set [k.x]) c) (h8 : c.p.ram 8 = k.x) :
    BitsAt c.p.ram (k.x + 1) (bitsRun 0 c.p) := by
  have m := near_rom
  simp only [Bool.and_eq_true] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, _⟩, _⟩, _⟩ := m
  have hc := h.here.code
  have c1 := codeAt_rom hc m1 (by simp [bitsCall])
  have c2 := codeAt_rom hc m2 (by simp [enemyBitsCode])
  have c3 := codeAt_rom hc m3 (by simp [addBitsCode])
  have c4 := codeAt_rom hc m4 (by simp [xOffscreenBitsData])
  have c5 := codeAt_rom hc m5 (by simp [getXOffscreenBitsCode])
  have c6 := codeAt_rom hc m6 (by simp [yOffscreenBitsData])
  have c7 := codeAt_rom hc m7 (by simp [getYOffscreenBitsCode])
  have c8 := codeAt_rom hc m8 (by simp [dividePDiffCode])
  have e1 := h.here.pc; have e2 := h.here.bad; have e3 := h.here.i; have e4 := h.here.sp; have hx := h.x
  clear h hc
  generalize c.p = p at *
  obtain ⟨⟨_, a, x, y, sp, fl⟩, r, prg, cyc, _⟩ := p
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4 hx h8 hk
  subst e1 e2 e4 hx
  have hI : (fl &&& 4 == 0) = false := by simpa using e3
  rcases hk with rfl | rfl
  · exact bits0 0 a y fl r prg cyc c1 c2 c3 c4 c5 c6 c7 c8 hI h8
  · exact bits1 0 a y fl r prg cyc c1 c2 c3 c4 c5 c6 c7 c8 hI h8

set_option maxRecDepth 100000 in
/-- The place on the screen, on the plain machine. -/
theorem foe_place {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8E8 0xF7 (.set [k.x]) c) (h8 : c.p.ram 8 = k.x) :
    PlaceAt c.p.ram (k.x + 1) (placeRun c.p) := by
  have m := near_rom
  simp only [Bool.and_eq_true] at m
  obtain ⟨⟨⟨_, m1⟩, m2⟩, m3⟩ := m
  have hc := h.here.code
  have c1 := codeAt_rom hc m1 (by simp [placeCall])
  have c2 := codeAt_rom hc m2 (by simp [enemyPlaceCode])
  have c3 := codeAt_rom hc m3 (by simp [addPlaceCode])
  have e1 := h.here.pc; have e2 := h.here.bad; have e3 := h.here.i; have e4 := h.here.sp; have hx := h.x
  clear h hc
  generalize c.p = p at *
  obtain ⟨⟨_, a, x, y, sp, fl⟩, r, prg, cyc, _⟩ := p
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at e1 e2 e3 e4 hx h8 hk
  subst e1 e2 e4 hx
  have hI : (fl &&& 4 == 0) = false := by simpa using e3
  rcases hk with rfl | rfl
  · exact place0 a y fl r prg cyc c1 c2 c3 hI h8
  · exact place1 a y fl r prg cyc c1 c2 c3 hI h8

/-! ## The two stretches with the solver alone -/

theorem in_list {l m : List UInt16} (h : within l m = true) {a : UInt16} (ha : a ∈ l) : a ∈ m := by simpa using List.all_eq_true.1 h a ha

theorem ran {hints : String} {k : Foe} {pc e : UInt16} {kept : List UInt16} {pre : Cells} {posts : List Cells} (hp : plainOk hints k pc e kept pre posts = true)
    (low : kept.all (· < 0x800) = true) {c : Plan.Core} (h : Here pc 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (p : Has pre c.p.ram) :
    Thru late.spec V c fun c' => Here e 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ (∃ l ∈ posts, Has l c'.p.ram) ∧ ∀ a ∈ kept, c'.p.ram a = c.p.ram a := by
  refine (across hp low (List.mem_singleton.2 rfl) h (p.app t).sort).mono ?_
  rintro c' ⟨a, ⟨l, hl, post⟩, b⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact ⟨a, post.right, ⟨l', hl', post.left⟩, b⟩

/-- From the box to the collision call. -/
theorem met {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} {c : Plan.Core} (h : Here 0xC8F1 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram)
    (o : Has (goneC k) c.p.ram ∨ Has (liveC k) c.p.ram) (z : k = 1 → Walker n c.p.ram 0) :
    Thru late.spec V c fun c' => Here 0xC8F7 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ (∀ a ∈ meetKept k, c'.p.ram a = c.p.ram a) ∧
      (Has (offC k) c'.p.ram ∨ Has (deadC k) c'.p.ram ∨ Has (liveC k) c'.p.ram) ∧ ∀ m, Walker m c.p.ram (1 - k) → Walker m c'.p.ram (1 - k) := by
  obtain ⟨q, hq, own⟩ : ∃ q ∈ [goneC k, liveC k], Has q c.p.ram := o.elim (fun o => ⟨_, by simp, o⟩) fun o => ⟨_, by simp, o⟩
  have low := List.all_eq_true.1 near_lists k hk
  simp only [Bool.and_eq_true, List.all_cons] at low
  have low := low.2.2.2.2.2.2.1
  have cls {C : Cells} {l : Cells} (hl : l ∈ after k C) {r : Ram} (p : Has l r) : (Has (offC k) r ∨ Has (deadC k) r ∨ Has (liveC k) r) ∧ Has C r := by
    simp only [after, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨.inl p.left, p.right⟩
    · exact ⟨.inr (.inl p.left), p.right⟩
    · exact ⟨.inr (.inr p.left), p.right⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine (ran (List.all_eq_true.1 near_meet0 q hq) low h t (own.app fun d hd => absurd hd List.not_mem_nil)).mono ?_
    rintro c' ⟨h', t', ⟨l, hl, p⟩, s⟩
    exact ⟨h', t', s, (cls hl p).1, fun m w => w.same fun a ha => s a (mem_of (l := wholeOf (1 - 0)) (by native_decide) ha)⟩
  · obtain ⟨C, z0⟩ := (z rfl).cls
    have go {hints : String} (hp : plainOk hints 1 0xC8F1 0xC8F7 (meetKept 1) (q ++ C.cells 0) (after 1 (C.cells 0)) = true) :
        Thru late.spec V c fun c' => Here 0xC8F7 0xF7 (.set [(1 : Foe).x]) c' ∧ Has (missTail 1) c'.p.ram ∧ (∀ a ∈ meetKept 1, c'.p.ram a = c.p.ram a) ∧
          (Has (offC 1) c'.p.ram ∨ Has (deadC 1) c'.p.ram ∨ Has (liveC 1) c'.p.ram) ∧ ∀ m, Walker m c.p.ram (1 - 1) → Walker m c'.p.ram (1 - 1) := by
      refine (ran hp low h t (own.app z0)).mono ?_
      rintro c' ⟨h', t', ⟨l, hl, p⟩, s⟩
      exact ⟨h', t', s, (cls hl p).1, fun m w => Walker.like (k := 0) w (fun a ha => s a (mem_of (l := placeOf 0) (by native_decide) ha)) z0 (cls hl p).2 id⟩
    have all := List.all_eq_true.1 near_meet1 q hq
    cases C with
    | live => exact go (List.all_eq_true.1 near_meet1_live q hq)
    | dead => exact go (List.all_eq_true.1 all _ (by simp [Cls.cells]))
    | off => exact go (List.all_eq_true.1 all _ (by simp [Cls.cells]))
    | flag => exact go (List.all_eq_true.1 all _ (by simp [Cls.cells]))

/-! ## The turn -/

theorem gxo_same {r r' : Ram} {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) (s : ∀ a ∈ carried k, r' a = r a) : gxoBits r' (k.x + 1) = gxoBits r (k.x + 1) := by
  have all := List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => within [k.page, k.pixel, 0x71A, 0x71B, 0x71C, 0x71D] (carried k)) = true) k hk
  have e {a : UInt16} (ha : a ∈ [k.page, k.pixel, 0x71A, 0x71B, 0x71C, 0x71D]) : r' a = r a := s a (in_list all ha)
  simp only [gxoBits, gxoR, gxoL, x_idx hk]
  rw [e (a := k.page) (by simp), e (a := k.pixel) (by simp), e (a := 0x71A) (by simp), e (a := 0x71B) (by simp), e (a := 0x71C) (by simp), e (a := 0x71D) (by simp)]

theorem live_own {k : Foe} : ∀ d ∈ liveC k, d.1 ∈ wholeOf k := by
  intro d hd; simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp [wholeOf]
theorem gone_own {k : Foe} : ∀ d ∈ goneC k, d.1 ∈ wholeOf k := by
  intro d hd; simp only [goneC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp [wholeOf]
theorem place_own {k : Foe} : ∀ a ∈ placeOf k, a ∈ wholeOf k := by
  intro d hd; simp only [placeOf, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp [wholeOf]

theorem page_low {u v : UInt8} {m : UInt16} (a : at16 u v ≤ m) (b : m < 0x4000) : u < 0x40 := by unfold at16 at a; bv_decide
theorem gap_of {u v p q : UInt8} {m : UInt16} (low : u < 0x40) (far : at16 u v + 14 ≤ at16 p q) (a : at16 p q ≤ m + 1) (b : m < 0x4000) : at16 u v + 13 ≤ m := by
  unfold at16 at *; bv_decide

/-- What holds at `$C8FA`: his cells, his box and the screen's edges are as at `$C8E0`. -/
structure LeftAlone (k : Foe) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xC8FA 0xF7 (.set [k.x]) c
  tl : Has (missTail k) c.p.ram
  same : ∀ a ∈ hisCells, c.p.ram a = r a
  /-- The slot is empty, or its goomba defeated or live. -/
  cls : Has (offC k) c.p.ram ∨ Has (deadC k) c.p.ram ∨ Has (liveC k) c.p.ram
  kept : ∀ a ∈ turnStack ++ looks ++ placeOf k, c.p.ram a = r a
  other : ∀ m, Walker m r (1 - k) → Walker m c.p.ram (1 - k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **A live goomba's turn, up to behind the collision call.** Mario is 14 pixels or more to the right of it: nothing of his changes. For slot 1 the
class of slot 0 has to be known, because the two meet in `EnemiesCollision`. -/
theorem beside {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} {m : UInt16} {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (l : Has (liveC k) c.p.ram) (z : k = 1 → Walker n c.p.ram 0) (st : Stands c.p.ram m)
    (low : c.p.ram k.page < 0x40) (far : at16 (c.p.ram k.page) (c.p.ram k.pixel) + 14 ≤ at16 (c.p.ram 0x6D) (c.p.ram 0x86)) :
    Thru late.spec V c (LeftAlone k c.p.ram) := by
  have ls := List.all_eq_true.1 near_lists k hk
  simp only [Bool.and_eq_true, List.all_cons] at ls
  obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, l1, l2, l3, l4, l5, _⟩ := ls
  have eight {c : Plan.Core} (t : Has (missTail k) c.p.ram) : c.p.ram 8 = k.x := by
    simpa [VS.mem] using t (8, .set [k.x]) (by simp [missTail, turnC])
  have hin {a : UInt16} (ha : a ∈ hisCells) : a ∈ carried k := by simp [carried, ha]
  have own : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ carried k := fun a ha => by
    simp only [carried, List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha]
  have mine : ∀ a ∈ wholeOf k, a ∈ carried k := fun a ha => own a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [ha])
  -- to `$C8E5`
  refine (ran (List.all_eq_true.1 near_attr k hk) l1 h t (fun d hd => absurd hd List.not_mem_nil)).bind ?_
  rintro c1 ⟨h1, t1, _, s1⟩
  -- the offscreen bits
  refine (worked (List.all_eq_true.1 near_bits k hk) l2 h1 t1 (Z := fun f => f.ram 0x3D1 &&& (0x0F : UInt8) = gxoBits c1.p.ram (k.x + 1) >>> (4 : UInt8))
    (foe_bits hk h1 (eight t1))).bind ?_
  rintro c2 ⟨h2, t2, s2, b2⟩
  -- the place on the screen
  refine (worked (List.all_eq_true.1 near_place k hk) l3 h2 t2 (Z := fun f => f.ram 0x3AE = objX c2.p.ram (k.x + 1) - c2.p.ram 0x71C)
    (foe_place hk h2 (eight t2))).bind ?_
  rintro c3 ⟨h3, t3, s3, b3⟩
  have e1 : ∀ a ∈ carried k, c1.p.ram a = c.p.ram a := fun a ha => s1 a (in_list w1 ha)
  have e2 : ∀ a ∈ carried k, c2.p.ram a = c.p.ram a := fun a ha => (s2 a (in_list w2 ha)).trans (e1 a ha)
  have e3 : ∀ a ∈ carried k, c3.p.ram a = c.p.ram a := fun a ha => (s3 a (in_list w3 (List.mem_cons_of_mem _ ha))).trans (e2 a ha)
  have l3' : Has (liveC k) c3.p.ram := l.same fun d hd => e3 _ (mine _ (live_own d hd))
  -- the drawing
  refine (ran (List.all_eq_true.1 near_draw k hk) l5 h3 t3 l3').bind ?_
  rintro c4 ⟨h4, t4, ⟨q, hq, own4⟩, s4⟩
  have d4 {a : UInt16} (ha : a ∈ hisCells ++ placeOf k) : c4.p.ram a = c.p.ram a :=
    (s4 a (by simp only [drawKept, List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha])).trans
      (e3 a ((List.mem_append.1 ha).elim hin fun ha => mine a (place_own a ha)))
  have d4' {a : UInt16} (ha : a ∈ turnStack ++ looks) : c4.p.ram a = c.p.ram a :=
    (s4 a (by simp only [drawKept, List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha])).trans
      (e3 a (by simp only [carried, List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha]))
  have two : ∀ a ∈ wholeOf (1 - k), a ∈ wholeOf 0 ++ wholeOf 1 := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact List.mem_append_right _ ha
    · exact List.mem_append_left _ ha
  have ot4 : ∀ a ∈ wholeOf (1 - k), c4.p.ram a = c.p.ram a := fun a ha =>
    (s4 a (by simp only [drawKept, List.mem_append]; simp [ha])).trans (e3 a (own a (two a ha)))
  have pg : c4.p.ram k.page = c.p.ram k.page := d4 (by simp [placeOf])
  have px : c4.p.ram k.pixel = c.p.ram k.pixel := d4 (by simp [placeOf])
  have ed {a : UInt16} (ha : a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16)) : c4.p.ram a = c.p.ram a := d4 (List.mem_append_left _ (by revert a; decide))
  have ed4 : edge16 c4.p.ram = edge16 c.p.ram := by simp only [edge16]; rw [ed (a := 0x71A) (by decide), ed (a := 0x71C) (by decide)]
  have seen : Smb.Routine.EnemyBox.Seen c4.p.ram (k.x + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s4 0x3AE (by simp [drawKept]), b3, (x_idx hk _).2, (x_idx hk _).2, px, ed (a := 0x71C) (by decide), e2 k.pixel (mine _ (by simp [wholeOf])), e2 0x71C (hin (by decide))]
    · rw [s4 0x3D1 (by simp [drawKept]), s3 0x3D1 (in_list w3 List.mem_cons_self), b2, gxo_same hk (r := c.p.ram) e1]
      congr 1
      simp only [gxoBits, gxoR, gxoL, x_idx hk]
      rw [pg, px, ed (a := 0x71A) (by decide), ed (a := 0x71B) (by decide), ed (a := 0x71C) (by decide), ed (a := 0x71D) (by decide)]
    · show at16 _ _ = edge16 c4.p.ram + 255
      rw [ed4, ed (a := 0x71B) (by decide), ed (a := 0x71D) (by decide)]; exact st.right
    · rw [ed (a := 0x71A) (by decide)]
      exact page_low st.seen.1 st.level
    · rw [(x_idx hk _).1, pg]; exact low
  -- the box
  refine (worked (List.all_eq_true.1 near_box k hk) l4 h4 t4 (Z := fun f => Clear c4.p.ram (k.x + 1) (f.ram (unseen k)) (f.ram (boxLeft k)) (f.ram (boxRight k)))
    (foe_box hk h4 (eight t4) seen)).bind ?_
  rintro c5 ⟨h5, t5, s5, b5⟩
  have e5 : ∀ a ∈ carried k, c5.p.ram a = c4.p.ram a := fun a ha => s5 a (in_list w4 ha)
  have o5 : Has (goneC k) c5.p.ram ∨ Has (liveC k) c5.p.ram := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (own4.same fun d hd => e5 _ (mine _ (gone_own d hd)))
    · exact .inr (own4.same fun d hd => e5 _ (mine _ (live_own d hd)))
  have z5 : k = 1 → Walker n c5.p.ram 0 := by
    rintro rfl
    refine (z rfl).same fun a ha => (e5 a (own a (List.mem_append_left _ ha))).trans ((s4 a ?_).trans (e3 a (own a (List.mem_append_left _ ha))))
    revert a; decide
  -- the level and the other enemies
  refine (met hk h5 t5 o5 z5).bind ?_
  rintro c6 ⟨h6, t6, s6, q6, w6⟩
  have e6 : ∀ a ∈ hisCells, c6.p.ram a = c.p.ram a := fun a ha =>
    (s6 a (by simp [meetKept, ha])).trans ((e5 a (hin ha)).trans (d4 (List.mem_append_left _ ha)))
  have his6 : HisBox c6.p.ram m (at16 (c4.p.ram 0x71A) (c4.p.ram 0x71C)) := by
    have := st.box
    unfold HisBox at this ⊢
    rw [e6 0x4AC (by decide), e6 0x4AE (by decide)]
    rwa [← ed4] at this
  -- the collision call
  have gap : at16 (objPage c4.p.ram (k.x + 1)) (objX c4.p.ram (k.x + 1)) + 13 ≤ m := by
    rw [(x_idx hk _).1, (x_idx hk _).2, pg, px]
    exact gap_of low far st.wall st.level
  have scr := st.seen
  rw [← ed4] at scr
  refine (no_contact hk (r0 := c4.p.ram) h6 t6 his6 ?_ gap scr.1 scr.2).mono ?_
  · rw [s6 (unseen k) (by simp [meetKept]), s6 (boxLeft k) (by simp [meetKept]), s6 (boxRight k) (by simp [meetKept])]; exact b5
  · rintro c7 ⟨h7, s7⟩
    have m7 {a : UInt16} (ha : a ∈ hisCells ++ turnStack ++ looks ++ wholeOf 0 ++ wholeOf 1 ++ [8]) : c7.p.ram a = c6.p.ram a := s7 a (in_list w5 ha)
    have both : ∀ a ∈ wholeOf 0 ++ wholeOf 1, c7.p.ram a = c6.p.ram a := fun a ha => m7 (by
      simp only [List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha])
    have self : ∀ a ∈ wholeOf k, a ∈ wholeOf 0 ++ wholeOf 1 := fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [ha]
    refine ⟨h7, t6.same fun d hd => ?_, fun a ha => (m7 (by simp only [List.mem_append]; simp [ha])).trans (e6 a ha), ?_, fun a ha => ?_, fun m w => ?_⟩
    · exact s7 _ (by have := List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => within ((missTail k).map (·.1)) (missKept k)) = true) k hk
                     exact in_list this (List.mem_map_of_mem hd))
    · have sub {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ wholeOf k) (h : Has l c6.p.ram) : Has l c7.p.ram := h.same fun d hd => both _ (self _ (hl d hd))
      exact q6.imp (sub (by simp [offC, wholeOf])) (·.imp (sub (by simp [deadC, wholeOf])) (sub live_own))
    · have h6 : c6.p.ram a = c5.p.ram a := s6 a (by simp only [meetKept, List.mem_append] at ha ⊢; rcases ha with (ha | ha) | ha <;> simp [ha])
      rcases List.mem_append.1 ha with hb | hb
      · exact ((m7 (by simp only [List.mem_append] at hb ⊢; rcases hb with hb | hb <;> simp [hb])).trans h6).trans
          ((e5 a (by simp only [carried, List.mem_append] at hb ⊢; rcases hb with hb | hb <;> simp [hb])).trans (d4' hb))
      · exact ((both a (self a (place_own a hb))).trans h6).trans ((e5 a (mine a (place_own a hb))).trans (d4 (List.mem_append_right _ hb)))
    · exact (w6 m (w.same fun a ha => (e5 a (own a (two a ha))).trans (ot4 a ha))).same fun a ha => both a (two a ha)

/-- **With the herd**: up to 401 movements of either slot (400 frames, and slot 0's movement before slot 1's turn), and Mario at pixel 3006 or more. -/
theorem Herd.beside {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n0 n1 : Nat} {m : UInt16} {c : Plan.Core} (H : Herd n0 n1 c.p.ram) (h0 : n0 ≤ 401) (h1 : n1 ≤ 401)
    (h : Here 0xC8E0 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (l : Has (liveC k) c.p.ram) (st : Stands c.p.ram m)
    (his : 3006 ≤ (at16 (c.p.ram 0x6D) (c.p.ram 0x86)).toNat) : Thru late.spec V c (LeftAlone k c.p.ram) := by
  have on : c.p.ram k.on = 1 := by simpa [VS.mem] using l (k.on, .set [1]) (by simp [liveC])
  have six : c.p.ram k.kind = 6 := by simpa [VS.mem] using l (k.kind, .set [6]) (by simp [liveC])
  have sv : (VS.set [0, 1, 2, 3, 4]).mem (c.p.ram k.state) = true := l (k.state, _) (by simp [liveC])
  have spot := Herd.spot (n := 401) ⟨H.zero.mono h0, H.one.mono h1, H.rest, H.six⟩ k (by rw [on]; decide) (by rw [six]; decide) (by
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at sv
    rcases sv with s | s | s | s | s <;> rw [s] <;> decide)
  unfold foeSpot at spot
  refine Surface.beside hk (n := n0) h t l (fun _ => H.zero) st ?_ ?_
  · rw [UInt8.lt_iff_toNat_lt]; show _ < 64; omega
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, at16_nat, show (14 : UInt16).toNat = 14 from rfl]; omega

#print axioms Surface.beside
#print axioms Herd.beside
end Smb.Level.Surface

import Smb.Level.Play.Stretch
import Smb.Level.Play.Cuts
import Smb.Sim.ScrollSeg
import Smb.Routine.MoveObjectHorizontally

/-!
# The horizontal movement of the things in the enemy slots

`driftJoint`: the routine `$BF02` to `$BF08` (`MoveEnemyHorizontally`) for the slot in X. It calls `$BF0F` with X one higher; that routine
is the exact sum of `Smb.Routine.moveObjectHorizontally`: page, pixel and move force as one number of 24 bits go up by 16 times the signed
speed. `FoeMoved.right` and `FoeMoved.left` say it in 256ths of a pixel: a speed of 8 is half a pixel to the right, `$F8` half a pixel to the
left. The cut stands at `$BF02` and not at `$BF0F`, because Mario, fireballs and bricks also go through `$BF0F`; only the slots
go through `$BF02`. `turnJoint`: the head of the loop over the six slots, which tells one slot's part of a frame from the next. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Routine
open Smb.Sim.Reader (nxt upd upd_same upd_other)

/-- The six slots of enemies, with the sixth for a power-up or the flagpole's flag. -/
abbrev Foe := Fin 6
def foeSlots : List Foe := List.finRange 6
theorem mem_foeSlots (k : Foe) : k ∈ foeSlots := List.mem_finRange k
def Foe.x (k : Foe) : UInt8 := k.val.toUInt8
def Foe.on (k : Foe) : UInt16 := 0x0F + k.val.toUInt16
def Foe.kind (k : Foe) : UInt16 := 0x16 + k.val.toUInt16
def Foe.state (k : Foe) : UInt16 := 0x1E + k.val.toUInt16
def Foe.speed (k : Foe) : UInt16 := 0x58 + k.val.toUInt16
def Foe.page (k : Foe) : UInt16 := 0x6E + k.val.toUInt16
def Foe.pixel (k : Foe) : UInt16 := 0x87 + k.val.toUInt16
def Foe.force (k : Foe) : UInt16 := 0x401 + k.val.toUInt16

/-- Where the slot is, in pixels from the start of the level. -/
def foeSpot (r : Ram) (k : Foe) : Nat := 256 * (r k.page).toNat + (r k.pixel).toNat

/-! ## The inner routine, from its table and its sum -/

/-- What `$BF0F` writes when called with stack pointer `s`. -/
def innerWrites (k : Foe) (s : UInt8) : List (UInt16 × UInt16) :=
  [(0, 2), (k.page, k.page), (k.pixel, k.pixel), (k.force, k.force), (stack s, stack s)]
/-- What the whole routine writes: also the return address. -/
def driftWrites (k : Foe) (s : UInt8) : List (UInt16 × UInt16) :=
  [(0, 2), (k.page, k.page), (k.pixel, k.pixel), (k.force, k.force), (stack (s - 2), stack s)]
/-- The same for any stack level in use. -/
def driftRanges (k : Foe) : List (UInt16 × UInt16) :=
  [(0, 2), (k.page, k.page), (k.pixel, k.pixel), (k.force, k.force), (0x1E0, 0x1FC)]

def innerCase : Case := ⟨[], [[]]⟩

/-- Checked by running it, for the slots and the stack levels `ss` at `$BF02`. -/
def Area.driftOk (A : Area) (hints : String) (ss : List UInt8) : Bool :=
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  A.limitsOk && ss.all fun s => decide (0xE2 ≤ s ∧ s ≤ 0xFC) && A.free [stack s, stack (s - 1)] &&
    foeSlots.all fun k => A.caseFits o f (.set [k.x + 1]) 0xBF0F 0xBF4C (s - 2) (innerWrites k (s - 2)) innerCase

/-- `Area.did` for one case, with the end still among the counters not visited before, so that a sum can be read off there. -/
theorem Area.case_at {A : Area} {o : Opts} {f : Cfg} {x : VS} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {q : Case} (hl : A.limitsOk = true)
    (hp : A.caseFits o f x pc end_ s w q = true) {c : Plan.Core} (h : At pc s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true)
    (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) : Thru A.spec (end_ :: V) c (A.Across end_ s w c.p.ram) := by
  simp only [Area.caseFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := hex y hy
    refine ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

private theorem move_bytes : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3F0F moveObjectHorizontallyCode = true := by native_decide

theorem foe_idx : ∀ k : Foe, k.x + 1 < 0x7A ∧ speedIdx (k.x + 1) = k.speed ∧ pageIdx (k.x + 1) = k.page ∧ posIdx (k.x + 1) = k.pixel ∧
    forceIdx (k.x + 1) = k.force := by decide

/-- The routine's sum, on the plain machine. -/
theorem inner_sum {k : Foe} {s : UInt8} {c : Plan.Core} (h : At 0xBF0F s c) (hx : c.p.regs.x = k.x + 1) :
    ∃ t, ((CPU.runTo (σ := Plain) 0xBF4C 40).run c.p).2 = t ∧ t.regs.pc = 0xBF4C ∧ t.bad = false ∧
      pos24 t.ram (k.x + 1) = (pos24 c.p.ram (k.x + 1) + sext (c.p.ram k.speed) * 16) &&& 0xFFFFFF := by
  have code := codeAt_rom h.code (l := moveObjectHorizontallyCode) (o := 0x3F0F) move_bytes (Nat.le_of_ble_eq_true rfl)
  have idx := foe_idx k
  have sum : Summary (k.x + 1) c.p.regs.s c.p.ram c.p.cyc (moveObjectHorizontallyRun c.p) := by
    have e1 := h.pc; have e2 := h.bad; have e3 := h.i
    generalize c.p = p at code e1 e2 e3 hx
    obtain ⟨⟨_, a, _, y, sp, fl⟩, r, prg, cyc, _⟩ := p
    simp only at e1 e2 hx; subst e1 e2 hx
    exact moveObjectHorizontally a _ y sp fl r prg cyc code (by simpa using e3) idx.1
  refine ⟨_, rfl, sum.2.1, sum.1, ?_⟩
  have := sum.2.2.2.2.2.2.1
  rwa [idx.2.1] at this

/-! ## The joint -/

/-- What passing the routine does to slot `k`. -/
structure FoeMoved (k : Foe) (r r' : Ram) : Prop where
  sum : pos24 r' (k.x + 1) = (pos24 r (k.x + 1) + sext (r k.speed) * 16) &&& 0xFFFFFF
  same : ∀ a, a < 0x800 → inRanges (driftRanges k) a = false → r' a = r a

/-- One of these slots has moved. -/
def OneMoved (ks : List Foe) (r r' : Ram) : Prop := ∃ k ∈ ks, FoeMoved k r r'

/-- X and `$08` have the same one value, one of the slots `ks`. -/
def slotOf (g : Global) (ks : List Foe) (b : Box) : Option Foe :=
  ks.find? fun k => b.x.sub (.set [k.x]) && (known g b 8).sub (.set [k.x])

def driftCut (g : Global) (ss : List UInt8) (ks : List Foe) : Cut where
  pc := 0xBF02
  pre b := ss.contains b.s && b.p.sub (.set flags) && low b && (slotOf g ks b).isSome
  after b := match slotOf g ks b with
    | some k => [{ pastBox b 0xBF08 (driftWrites k b.s) [] with x := .set [k.x] }]
    | none => []

def driftCode : List (UInt16 × UInt8) :=
  [(0xBF02, 0xE8), (0xBF03, 0x20), (0xBF04, 0x0F), (0xBF05, 0xBF), (0xBF06, 0xA6), (0xBF07, 0x08), (0xBF4C, 0x60)]
theorem rom_driftCode : driftCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide

theorem drift_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : driftCode.contains (a, v) = true) :
    s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_driftCode _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

/-- The stack facts of one level, and which cells the routine leaves alone. -/
def levelOk (s : UInt8) : Bool :=
  s - 2 + 2 == s && stack (s - 2 + 1) == stack (s - 1) && stack (s - 2 + 2) == stack s && stack (s - 1) != stack s &&
  !decide (stack s < 0x100) && !decide (stack (s - 1) < 0x100) &&
  foeSlots.all fun k => !inRanges (innerWrites k (s - 2)) (stack s) && !inRanges (innerWrites k (s - 2)) (stack (s - 1)) &&
    inRanges (driftWrites k s) (stack s) && inRanges (driftWrites k s) (stack (s - 1)) && saved.all (fun a => !inRanges (driftRanges k) a) &&
    !inRanges (driftWrites k s) 8 && [k.speed, k.page, k.pixel, k.force].all (fun a => a != stack s && a != stack (s - 1)) &&
    (List.range 0x800).all fun a => (inRanges (driftWrites k s) a.toUInt16 || !inRanges (innerWrites k (s - 2)) a.toUInt16) &&
      (inRanges (driftRanges k) a.toUInt16 || !inRanges (driftWrites k s) a.toUInt16)

theorem levels_ok : ((List.range 256).map Nat.toUInt8).all (fun s => !decide (0xE2 ≤ s ∧ s ≤ 0xFC) || levelOk s) = true := by native_decide

theorem slotOf_some {g : Global} {ks : List Foe} {b : Box} {k : Foe} (h : slotOf g ks b = some k) :
    k ∈ ks ∧ b.x.sub (.set [k.x]) = true ∧ (known g b 8).sub (.set [k.x]) = true := by
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa only [Bool.and_eq_true] using this⟩

open Ins Scroll in
/-- **The movement of one slot**: a frame gets to `$BF02` with one of the slots `ks`. With `ks = [k]` between the cuts `turnJoint k` and
`turnJoint (k + 1)`, slot `k` moves at most once in a frame. -/
def driftJoint (A : Area) {hints : String} {ss : List UInt8} (hp : A.driftOk hints ss = true) (ks : List Foe) : Joint A where
  cut := driftCut A.G ss ks
  eff := OneMoved ks
  sound := by
    intro b c hpc hpre f _
    have hh := f.hold
    simp only [driftCut, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Option.isSome_iff_exists] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, k, h4⟩ := hpre
    obtain ⟨h0, h5, h6⟩ := slotOf_some h4
    simp only [Area.driftOk, Bool.and_eq_true] at hp
    obtain ⟨hl, hp⟩ := hp
    have hp := List.all_eq_true.1 hp b.s h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨range, hfree⟩, hp⟩ := hp
    have hp := List.all_eq_true.1 hp k (mem_foeSlots k)
    have lv := List.all_eq_true.1 levels_ok b.s (mem_allBytes b.s)
    rw [show decide (0xE2 ≤ b.s ∧ b.s ≤ 0xFC) = true from decide_eq_true range] at lv
    simp only [Bool.not_true, Bool.false_or, levelOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not] at lv
    obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, lk⟩ := lv
    have lk := List.all_eq_true.1 lk k (mem_foeSlots k)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.mem_range] at lk
    obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := lk
    have x0 : c.p.regs.x = k.x := by simpa [VS.mem] using VS.sub_sound h5 hh.x
    have r8 : c.p.ram 8 = k.x := by simpa [VS.mem] using VS.sub_sound h6 (known_mem hh 8)
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound h2 hh.p)
    have q0 := f.mem.quiet hl
    have K0 : ∀ a ∈ K, a ∉ [stack b.s, stack (b.s - 1)] := by
      have : ∀ s : UInt8, ∀ a ∈ K, a ≠ stack s := by
        intro s a ha
        simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> (unfold stack; bv_decide)
      intro a ha h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (this _ a ha) (this _ a ha)
    have B {a v} (h : driftCode.contains (a, v) = true) := drift_byte f.code (a := a) (v := v) h
    have R (a : UInt16) (h : 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC) : Rom a := ⟨h.1, h.2.1, h.2.2⟩
    have is0 : Is c.p.prg ⟨0xBF02, c.p.regs.a, k.x, c.p.regs.y, b.s, c.p.regs.p⟩ c.p.ram c := by
      refine ⟨?_, rfl, rfl, hh.bad, f.ctrl⟩
      have e1 : c.p.regs.pc = 0xBF02 := hh.pc.trans hpc
      have e2 := hh.sp
      generalize c.p.regs = g at e1 e2 x0
      obtain ⟨_, _, _, _, _, _⟩ := g
      simp only at e1 e2 x0; subst e1 e2 x0; rfl
    -- up to the call
    refine one (inx (n := 0xBF03) (R _ (by decide)) (irq fl) (B (by decide)) (by decide)) q0 (at_ok (a := 0xBF02) rfl) ?_ c is0
    have f1 := (nz_3C c.p.regs.p (k.x + 1)).trans fl
    refine one (jsr (b := 0x0F) (c := 0xBF) (n := 0xBF0F) (u := 0xBF) (v := 0x05) (R _ (by decide)) (irq f1) (B (by decide)) (B (by decide))
      (B (by decide)) (by decide) (by decide) (by decide) (by decide)) q0 (at_ok (a := 0xBF03) rfl) ?_
    intro c1 I
    have r1 (i : UInt16) (n1 : i ≠ stack b.s) (n2 : i ≠ stack (b.s - 1)) : c1.p.ram i = c.p.ram i := by
      rw [I.ram]; exact (upd_other _ _ _ _ n2).trans (upd_other _ _ _ _ n1)
    have s1 : c1.p.ram (stack (b.s - 1)) = 0x05 := by rw [I.ram]; exact upd_same _ _ _
    have s0 : c1.p.ram (stack b.s) = 0xBF := by rw [I.ram]; exact (upd_other _ _ _ _ (Ne.symm l4)).trans (upd_same _ _ _)
    have m1 : A.Mem c1.p.ram := f.mem.write hl hfree K0 fun i hi => r1 i (by rintro rfl; exact hi (by simp)) (by rintro rfl; exact hi (by simp))
    have at1 : At 0xBF0F (b.s - 2) c1 :=
      ⟨by rw [I.regs], fun i hi => by rw [I.prg]; exact f.code i hi, I.bad, by rw [I.regs]; exact irq f1, I.nmi, by rw [I.regs]⟩
    have x1 : c1.p.regs.x = k.x + 1 := by rw [I.regs]
    -- the inner routine
    have tab := Area.case_at hl hp at1 (by rw [I.regs]; exact f1) (by rw [x1]; simp [VS.mem]) (fun d hd => absurd hd List.not_mem_nil) m1
    have val := tab.value (b := 0xBF4C) List.mem_cons_self (fun _ a => a.here.pc) (inner_sum at1 x1)
    refine (val.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).bind ?_
    rintro c2 ⟨a2, sum⟩
    have low16 {s : UInt8} : stack s < 0x800 := by unfold stack; bv_decide
    have t0 : c2.p.ram (stack b.s) = 0xBF := (a2.same _ low16 k1).trans s0
    have t1 : c2.p.ram (stack (b.s - 1)) = 0x05 := (a2.same _ low16 k2).trans s1
    have q2 := a2.mem.quiet hl
    have B2 {a v} (h : driftCode.contains (a, v) = true) := drift_byte a2.here.code (a := a) (v := v) h
    have is2 : Is c2.p.prg ⟨0xBF4C, c2.p.regs.a, c2.p.regs.x, c2.p.regs.y, b.s - 2, c2.p.regs.p⟩ c2.p.ram c2 := by
      refine ⟨?_, rfl, rfl, a2.here.bad, a2.here.nmiOff⟩
      have e1 := a2.here.pc
      have e2 := a2.here.sp
      generalize c2.p.regs = g at e1 e2
      obtain ⟨_, _, _, _, _, _⟩ := g
      simp only at e1 e2; subst e1 e2; rfl
    -- and back
    refine one (rts (l := 0x05) (h := 0xBF) (n := 0xBF06) (R _ (by decide)) (irq a2.flags) (B2 (by decide)) (by rw [l2]; exact t1) (by rw [l3]; exact t0)
      (by decide) (by decide)) q2 (at_ok (a := 0xBF4C) rfl) ?_ c2 is2
    refine one (ldx_zp (b := 0x08) (n := 0xBF08) (R _ (by decide)) (irq a2.flags) (B2 (by decide)) (B2 (by decide)) (by decide)) q2
      (at_ok (a := 0xBF06) rfl) ?_
    intro c3 J
    have same (i : UInt16) (hi : i < 0x800) (hw : inRanges (driftWrites k b.s) i = false) : c3.p.ram i = c.p.ram i := by
      have w := (k8 i.toNat (UInt16.lt_iff_toNat_lt.1 hi)).1
      rw [show i.toNat.toUInt16 = i from UInt16.ofNat_toNat, hw] at w
      rw [J.ram, a2.same i hi (w.resolve_left (by decide)), r1 i (by rintro rfl; rw [k3] at hw; cases hw) (by rintro rfl; rw [k4] at hw; cases hw)]
    have same' (i : UInt16) (hi : i < 0x800) (hw : inRanges (driftRanges k) i = false) : c3.p.ram i = c.p.ram i := by
      have w := (k8 i.toNat (UInt16.lt_iff_toNat_lt.1 hi)).2
      rw [show i.toNat.toUInt16 = i from UInt16.ofNat_toNat, hw] at w
      exact same i hi (w.resolve_left (by decide))
    have x3 : c3.p.regs.x = k.x := by
      rw [J.regs]; show c2.p.ram 8 = k.x
      rw [← J.ram, same 8 (by decide) k6, r8]
    have f3 : c3.p.regs.p &&& 0x3C = 0x24 := by rw [J.regs]; exact (nz_3C _ _).trans a2.flags
    have a3 : A.Across 0xBF08 b.s (driftWrites k b.s) c.p.ram c3 :=
      ⟨⟨by rw [J.regs], fun i hi => by rw [J.prg]; exact a2.here.code i hi, J.bad, irq f3, J.nmi, by rw [J.regs]; exact l1⟩, f3,
        by rw [J.ram]; exact a2.mem, same⟩
    have g := past_fit f rfl h3 a3 (new := []) fun d hd => absurd hd List.not_mem_nil
    refine Thru.done J.bad (by rw [J.ram]; exact q2) ⟨⟨{ pastBox b 0xBF08 (driftWrites k b.s) [] with x := .set [k.x] }, ?_,
      ⟨g.code, g.ctrl, { g.hold with x := by rw [x3]; simp [VS.mem] }, g.mem⟩⟩, ⟨k, h0, ?_, same'⟩, fun i hi => same' i (by revert i; decide) (k5 i hi)⟩
    · simp only [driftCut, h4]; exact List.mem_singleton.2 rfl
    · have idx := foe_idx k
      have c1c {i : UInt16} (hi : i ∈ [k.speed, k.page, k.pixel, k.force]) : c1.p.ram i = c.p.ram i := r1 i (k7 i hi).1 (k7 i hi).2
      rw [J.ram, sum]
      simp only [pos24, idx.2.2.1, idx.2.2.2.1, idx.2.2.2.2]
      rw [c1c (i := k.speed) (by simp), c1c (i := k.page) (by simp), c1c (i := k.pixel) (by simp), c1c (i := k.force) (by simp)]

/-! ## The head of the loop over the slots -/

/-- `stx $08` at `$AF03`: slot `k` has its turn. -/
def turnFam (k : Foe) : List Family := [⟨[(8, 8)], [⟨[], [[(8, .set [k.x])]]⟩]⟩]
def Area.turnOk (A : Area) (hints : String) : Bool := foeSlots.all fun k => A.familiesOk hints (.set [k.x]) 0xAF03 0xAF05 0xF9 (turnFam k)
theorem turn_fit : foeSlots.all (fun k => familiesFit (turnFam k) [(8, 8)] [[(8, .set [k.x])]]) = true := by native_decide

/-- Slot `k` has its turn, and nothing else changes. -/
def Turn (k : Foe) (r r' : Ram) : Prop := r' 8 = k.x ∧ ∀ a, a < 0x800 → a ≠ 8 → r' a = r a

theorem only_8 {a : UInt16} (hn : a ≠ 8) : inRanges [(8, 8)] a = false := by
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false]
  bv_decide

/-- The cut in front of slot `k`. Six of these part the loop, so that the movements behind each belong to one slot. -/
def turnJoint (A : Area) {hints : String} (hp : A.turnOk hints = true) (k : Foe) : Joint A :=
  let j := stretchJoint A (List.all_eq_true.1 hp k (mem_foeSlots k)) [(8, 8)] [] [[(8, .set [k.x])]]
    (List.all_eq_true.1 turn_fit k (mem_foeSlots k)) (by decide) (fun _ => True)
    fun _ _ _ _ => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun d hd => absurd hd List.not_mem_nil⟩
  { cut := j.cut, eff := Turn k, sound := fun h p f _ => (j.sound h p f True.intro).mono fun _ x => by
      refine ⟨x.1, ?_, x.2.2⟩
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := x.2.1
      rw [turnFam, List.mem_singleton] at hF; subst hF
      rw [List.mem_singleton] at hq; subst hq
      rw [List.mem_singleton] at hl; subst hl
      exact ⟨by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl), fun a ha hn => same a ha (only_8 hn)⟩ }

/-! ## In numbers -/

/-- Where the slot is, in 256ths of a pixel: the fraction is the move force. -/
def foeFine (r : Ram) (k : Foe) : Nat := 256 * foeSpot r k + (r k.force).toNat

theorem foeSpot_fine (r : Ram) (k : Foe) : foeSpot r k = foeFine r k / 256 := by
  have := (r k.force).toNat_lt
  unfold foeFine; omega

private theorem fine_32 (r : Ram) (k : Foe) :
    foeFine r k = (((r k.page).toUInt32 <<< 16) ||| ((r k.pixel).toUInt32 <<< 8) ||| (r k.force).toUInt32).toNat := by
  have e (a b c : UInt8) : (a.toUInt32 <<< 16) ||| (b.toUInt32 <<< 8) ||| c.toUInt32 = a.toUInt32 * 65536 + b.toUInt32 * 256 + c.toUInt32 := by bv_decide
  have := (r k.page).toNat_lt; have := (r k.pixel).toNat_lt; have := (r k.force).toNat_lt
  simp only [foeFine, foeSpot, e, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.toNat_ofNat]
  omega

private theorem right_bits (P Q : UInt32) (v : UInt8) (hv : v < 0x80) (hP : P ≤ 0xFFFFFF) (h16 : P + v.toUInt32 * 16 ≤ 0xFFFFFF)
    (h : Q = (P + sext v * 16) &&& 0xFFFFFF) : Q = P + v.toUInt32 * 16 := by
  unfold sext at h; bv_decide

private theorem left_bits (P Q : UInt32) (v : UInt8) (hv : 0x80 ≤ v) (hP : P ≤ 0xFFFFFF) (h16 : (256 - v.toUInt32) * 16 ≤ P)
    (h : Q = (P + sext v * 16) &&& 0xFFFFFF) : Q + (256 - v.toUInt32) * 16 = P ∧ Q ≤ P := by
  unfold sext at h; bv_decide

private theorem FoeMoved.cells {k : Foe} {r r' : Ram} (d : FoeMoved k r r') :
    ((r' k.page).toUInt32 <<< 16) ||| ((r' k.pixel).toUInt32 <<< 8) ||| (r' k.force).toUInt32 =
      (((r k.page).toUInt32 <<< 16) ||| ((r k.pixel).toUInt32 <<< 8) ||| (r k.force).toUInt32) + sext (r k.speed) * 16 &&& 0xFFFFFF := by
  have idx := foe_idx k
  have := d.sum
  simpa only [pos24, idx.2.2.1, idx.2.2.2.1, idx.2.2.2.2] using this

private theorem fine_lt (a b c : UInt8) : (a.toUInt32 <<< 16) ||| (b.toUInt32 <<< 8) ||| c.toUInt32 ≤ 0xFFFFFF := by bv_decide

/-- **To the right**, exactly: a speed `v` below `$80` is `v` sixteenths of a pixel. -/
theorem FoeMoved.right {k : Foe} {r r' : Ram} (d : FoeMoved k r r') (v : r k.speed < 0x80) (h : foeFine r k + 16 * (r k.speed).toNat < 0x1000000) :
    foeFine r' k = foeFine r k + 16 * (r k.speed).toNat := by
  have sv := (r k.speed).toNat_lt
  have t : (r k.speed).toUInt32.toNat = (r k.speed).toNat := UInt8.toNat_toUInt32 _
  rw [fine_32] at h
  have b := right_bits _ _ _ v (fine_lt _ _ _) (by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_mul, t, show (16 : UInt32).toNat = 16 from rfl, show (0xFFFFFF : UInt32).toNat = 0xFFFFFF from rfl]
    omega) d.cells
  rw [fine_32, fine_32, b, UInt32.toNat_add, UInt32.toNat_mul, t, show (16 : UInt32).toNat = 16 from rfl]
  omega

/-- **To the left**, exactly. -/
theorem FoeMoved.left {k : Foe} {r r' : Ram} (d : FoeMoved k r r') (v : 0x80 ≤ r k.speed) (h : 16 * (256 - (r k.speed).toNat) ≤ foeFine r k) :
    foeFine r' k + 16 * (256 - (r k.speed).toNat) = foeFine r k := by
  have sv := (r k.speed).toNat_lt
  have t : (r k.speed).toUInt32.toNat = (r k.speed).toNat := UInt8.toNat_toUInt32 _
  have w : ((256 - (r k.speed).toUInt32) * 16).toNat = 16 * (256 - (r k.speed).toNat) := by
    have le : (r k.speed).toUInt32 ≤ 256 := UInt32.le_iff_toNat_le.2 (by rw [t]; exact Nat.le_of_lt sv)
    rw [UInt32.toNat_mul, UInt32.toNat_sub_of_le _ _ le, t, show (16 : UInt32).toNat = 16 from rfl, show (256 : UInt32).toNat = 256 from rfl]
    omega
  rw [fine_32] at h
  obtain ⟨b, le⟩ := left_bits _ _ _ v (fine_lt _ _ _) (UInt32.le_iff_toNat_le.2 (by rw [w]; exact h)) d.cells
  have le := UInt32.le_iff_toNat_le.1 le
  have P := UInt32.le_iff_toNat_le.1 (fine_lt (r k.page) (r k.pixel) (r k.force))
  rw [show (0xFFFFFF : UInt32).toNat = 0xFFFFFF from rfl] at P
  have b := congrArg UInt32.toNat b
  rw [UInt32.toNat_add, w] at b
  rw [fine_32, fine_32]
  omega

/-- The other slots stay where they are, and no slot's flag, kind, state or speed changes. -/
theorem FoeMoved.other {k : Foe} {r r' : Ram} (d : FoeMoved k r r') :
    (∀ j, j ≠ k → foeFine r' j = foeFine r j) ∧ ∀ j : Foe, r' j.on = r j.on ∧ r' j.kind = r j.kind ∧ r' j.state = r j.state ∧ r' j.speed = r j.speed := by
  have t : ∀ k j : Foe, (j ≠ k → inRanges (driftRanges k) j.page = false ∧ inRanges (driftRanges k) j.pixel = false ∧ inRanges (driftRanges k) j.force = false) ∧
      inRanges (driftRanges k) j.on = false ∧ inRanges (driftRanges k) j.kind = false ∧ inRanges (driftRanges k) j.state = false ∧ inRanges (driftRanges k) j.speed = false ∧
      j.page < 0x800 ∧ j.pixel < 0x800 ∧ j.force < 0x800 ∧ j.on < 0x800 ∧ j.kind < 0x800 ∧ j.state < 0x800 ∧ j.speed < 0x800 := by decide
  refine ⟨fun j h => ?_, fun j => ?_⟩ <;> obtain ⟨a, b1, b2, b3, b4, l1, l2, l3, l4, l5, l6, l7⟩ := t k j
  · unfold foeFine foeSpot; rw [d.same _ l1 (a h).1, d.same _ l2 (a h).2.1, d.same _ l3 (a h).2.2]
  · exact ⟨d.same _ l4 b1, d.same _ l5 b2, d.same _ l6 b3, d.same _ l7 b4⟩

#print axioms driftJoint
#print axioms turnJoint
#print axioms FoeMoved.right
#print axioms FoeMoved.left
end Smb.Level.Play

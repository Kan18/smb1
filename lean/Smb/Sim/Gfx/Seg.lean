import Smb.Sim.Gfx.Checks
import Smb.Sim.Gfx.Call
import Smb.Sim.RunDone
import Smb.Sim.ScrollSeg
import Smb.Sim.Dispatch
import Smb.Sim.Leaf.HeadColl

/-!
# `PlayerGfxHandler` (`$AF16` → `$AF19`, S = `$F9`) as a staged segment

`done_gfx`: from `Stage Inv r $AF16 $F9` the run reaches `$AF19` in `Stage Inv (gfxApply r) $AF19 $F9`, for every
device, given

* `GfxKeeps Inv`: the invariant survives RAM that equals `gfxApply` of the old RAM on every cell below `$800`
  outside `GfxOut` (scratch `$00`-`$07`, stack `$1F0`-`$1F9`, sprite page `$200`-`$2FF`, `$6D5`);
* `Inv x → x $6E4 = 4 ∧ x $711 = 0` (the player's sprite offset, and no fireball-throw pose pending).

By cases on the model RAM (the blink and swim conditions read model cells only):

* blink skip: table **B**; every cell but the return address unchanged, and `gfxApply r = r`;
* otherwise **P1a**/**P1b** (safety) with `gfx_call` (the values) to `$EFC6`, then **P2n** (S = `$F5`) or, swimming,
  **P2s** (S = `$F3`) to `$AF19` (`seg_comp`); P2 protects every cell outside `GfxOut`.
-/
set_option maxRecDepth 100000

namespace Smb.Sim.Gfx
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Bgc Smb.Hardware Smb.Model.Play
open Smb.Routine

/-- The cells below `$800` the handler writes outside the model. -/
def GfxOut (i : UInt16) : Bool := i < 8 || (0x1F0 ≤ i && i ≤ 0x1F9) || (0x200 ≤ i && i ≤ 0x2FF) || i == 0x6D5

/-- The segment's post: at `$AF19`, S = `$F9`, RAM = `gfxApply` of the entry RAM outside `GfxOut`. -/
def GfxPost (c c' : Plan.Core) : Prop :=
  At 0xAF19 0xF9 c' ∧ ∀ i, i < 0x800 → GfxOut i = false → c'.p.ram i = gfxApply c.p.ram i

/-- **The invariant survives the handler.** -/
def GfxKeeps (Inv : Ram → Prop) : Prop :=
  ∀ x y, Inv x → (∀ i, i < 0x800 → GfxOut i = false → y i = gfxApply x i) → Inv y

/-! ## Small facts -/

theorem all_lt800 {f : UInt16 → Bool} (h : (List.range 0x800).all (fun n => f n.toUInt16) = true) {i : UInt16}
    (hi : i < 0x800) : f i = true := by
  have hn : i.toNat < 0x800 := by have := UInt16.lt_iff_toNat_lt.mp hi; simpa using this
  have e := List.all_eq_true.mp h i.toNat (List.mem_range.mpr hn)
  have ex : i.toNat.toUInt16 = i := UInt16.ofNat_toNat
  rwa [ex] at e

theorem protB_ok : (List.range 0x800).all (fun n => GfxOut n.toUInt16 || cfgB.protFn n.toUInt16) = true := by
  native_decide
theorem protN_ok : (List.range 0x800).all (fun n => GfxOut n.toUInt16 || cfgN.protFn n.toUInt16) = true := by
  native_decide
theorem protS_ok : (List.range 0x800).all (fun n => GfxOut n.toUInt16 || cfgS.protFn n.toUInt16) = true := by
  native_decide

theorem prot_of {cfg : Config.C} (h : (List.range 0x800).all (fun n => GfxOut n.toUInt16 || cfg.protFn n.toUInt16) = true)
    {i : UInt16} (hi : i < 0x800) (ho : GfxOut i = false) : cfg.protFn i = true := by
  have := all_lt800 (f := fun i => GfxOut i || cfg.protFn i) h hi; simpa [ho] using this

theorem odds_mem {v : UInt8} (h : v &&& 1 ≠ 0) : odds.mem v = true := by
  have e := u8_all (fun v => v &&& 1 == 0 || odds.mem v) (by native_decide) v
  simp only [Bool.or_eq_true, beq_iff_eq] at e; exact e.resolve_left h
theorem evens_mem {v : UInt8} (h : v &&& 1 = 0) : evens.mem v = true := by
  have e := u8_all (fun v => v &&& 1 != 0 || evens.mem v) (by native_decide) v
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at e; exact e.resolve_left fun hne => hne h
theorem nz_mem {v : UInt8} (h : v ≠ 0) : (rng 1 0xFF).mem v = true := by
  have e := u8_all (fun v => v == 0 || (rng 1 0xFF).mem v) (by native_decide) v
  simp only [Bool.or_eq_true, beq_iff_eq] at e; exact e.resolve_left h

theorem p1Free_out {i : UInt16} (h : GfxOut i = false) : p1Free i = false := by
  revert h; simp only [GfxOut, p1Free]; bv_decide

theorem mcell_out {i : UInt16} (h : Mcell i = true) : GfxOut i = false := by
  revert h; simp only [Mcell, GfxOut]; bv_decide

theorem dV_of_okG {a : UInt16} (h : okG a = true) : dV [0xAF16, 0xAF19] a = true := by
  have e : bndLit = bndList := rfl
  simp only [okG, e, Bool.or_eq_true, Bool.not_eq_true'] at h
  simp only [dV, Bnd, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem okG_of_dom {T : Table} (h : domG T = true) {a : UInt16} (ha : (!(T.at a).isEmpty) = true) : okG a = true := by
  have e := List.all_eq_true.mp h a.toNat (List.mem_range.mpr (UInt16.toNat_lt _))
  have ex : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  rw [ex] at e
  simp only [Bool.not_eq_true', Bool.or_eq_true] at ha e
  rcases e with e | e
  · rw [e] at ha; cases ha
  · exact e

theorem box_holds' {pc : UInt16} {s : UInt8} {cs : List (UInt16 × VS)} {prot : UInt16 → Bool} {c : Plan.Core}
    (h : At pc s c) (hc : ∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true) :
    Holds prot G0 c.p.ram { pc, s, a := .top, x := .top, y := .top, p := PI, cells := cs } c.p where
  pc := h.pc
  sp := h.sp
  a := rfl
  x := rfl
  y := rfl
  p := pi_mem _ h.i
  i := h.i
  bad := h.bad
  cells := hc
  glob := fun _ => rfl
  frame := fun _ _ => rfl

theorem gfxApply_blink {r : Ram} (h : gfxBlink r = true) : gfxApply r = r := by
  simp [gfxApply, h]

theorem seg_or {P A B : Plan.Core → Prop} {D₁ D₂ : UInt16 → Bool} {s : UInt16} {Q : Plan.Core → Plan.Core → Prop}
    (h₁ : SegOk (fun c => P c ∧ A c) D₁ s Q) (h₂ : SegOk (fun c => P c ∧ B c) D₂ s Q) (hab : ∀ c, P c → A c ∨ B c) :
    SegOk P (fun a => D₁ a || D₂ a) s Q := by
  intro δ _ t hp k hk
  rcases hab _ hp with h | h
  · obtain ⟨b, g, q⟩ := h₁ δ t ⟨hp, h⟩ k hk
    exact ⟨b, fun j hj => ⟨(g j hj).1, by simp [(g j hj).2]⟩, q⟩
  · obtain ⟨b, g, q⟩ := h₂ δ t ⟨hp, h⟩ k hk
    exact ⟨b, fun j hj => ⟨(g j hj).1, by simp [(g j hj).2]⟩, q⟩

/-! ## The blink skip -/

theorem decB : checkM Smb.Slice.rom cfgB.exitFn cfgB.protFn G0 TB = true ∧ cfgB.exit = [0xAF19] ∧
    entryIn G0 TB eB = true ∧ allBoxes TB segBoxOk = true ∧ domG TB = true ∧
    (TB.at 0xAF19).all (fun b => b.s == 0xF9) = true := by
  have h := checkB_ok
  simp only [checkB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

/-- A table to `$AF19` whose boxes there have S = `$F9` gives `At $AF19 $F9` and the frame. -/
theorem post_af19 {T : Table} {prot : UInt16 → Bool} {c c' : Plan.Core} (h : TabAt T prot c c')
    (hpc : c'.p.regs.pc = 0xAF19) (hs : (T.at 0xAF19).all (fun b => b.s == 0xF9) = true) :
    At 0xAF19 0xF9 c' ∧ ∀ i, prot i = true → c'.p.ram i = c.p.ram i := by
  obtain ⟨hcode, hctrl, b, hb, hh⟩ := h
  rw [hpc] at hb
  have he := List.all_eq_true.mp hs b hb
  simp only [beq_iff_eq] at he
  exact ⟨⟨hpc, hcode, hh.bad, hh.i, hctrl, hh.sp.trans he⟩, hh.frame⟩

/-- A table with the one exit `$AF19`, as a `SegOk` to `$AF19`. -/
theorem seg_af19 {T : Table} {cfg : Config.C} {e : Box} {Pre : Plan.Core → Prop}
    (hchk : checkM Smb.Slice.rom cfg.exitFn cfg.protFn G0 T = true) (hex : cfg.exit = [0xAF19])
    (hent : entryIn G0 T e = true) (hall : allBoxes T segBoxOk = true)
    (hs : (T.at 0xAF19).all (fun b => b.s == 0xF9) = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Holds cfg.protFn G0 c.p.ram e c.p) :
    SegOk Pre (fun a => !(T.at a).isEmpty) 0xAF19
      (fun c c' => At 0xAF19 0xF9 c' ∧ ∀ i, cfg.protFn i = true → c'.p.ram i = c.p.ram i) := by
  have h := seg_of_boxes hchk hent hall hpre
  have ex : ∀ a, cfg.exitFn a = [0xAF19].contains a := fun a => by rw [Config.C.exitFn, hex]
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := h δ t hp k (fun j hj => by rw [ex]; simpa using hk j hj)
  refine ⟨b, g, fun hpc => post_af19 (q (by rw [ex]; simpa using hpc)) hpc hs⟩

theorem segB : SegOk (fun c => At 0xAF16 0xF9 c ∧ gfxBlink c.p.ram = true) (fun a => !(TB.at a).isEmpty) 0xAF19
    GfxPost := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := decB
  refine seg_mono (seg_af19 h1 h2 h3 h4 h6 fun c ⟨hat, hb⟩ => ⟨hat.code, hat.nmiOff, box_holds' hat ?_⟩)
    (fun _ h => h) ?_
  · simp only [gfxBlink, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact odds_mem hb.2
    · exact nz_mem hb.1
  · rintro c c' ⟨-, hb⟩ ⟨hat, hfr⟩
    refine ⟨hat, fun i hi ho => ?_⟩
    rw [hfr i (prot_of protB_ok hi ho), gfxApply_blink hb]

/-! ## No blink skip: `$AF16` → `$EFC6` -/

theorem rom_gfx : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2F16 jsrGfx = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x6EE9 gfxHead = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x6FBE rpsHead = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x6FEC gfxProcCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x70B0 gfxSizeCode = true := by native_decide

/-- Phase 1's post: at `$EFC6`, the stack as `stk1` says, `$07` = 4, and `gfxApply` outside `p1Free`. -/
def Q1 (c c' : Plan.Core) : Prop :=
  At 0xEFC6 c'.p.regs.s c' ∧ c'.p.ram 0x07 = 4 ∧ c'.p.ram 0x1F8 = 0x18 ∧ c'.p.ram 0x1F9 = 0xAF ∧
    stk1 (gfxSwim c.p.ram) c'.p.regs.s c'.p.ram = true ∧ ∀ i, p1Free i = false → c'.p.ram i = gfxApply c.p.ram i

theorem post1 (δ : Type) [Device δ] (t : Plan.Mach δ) (hat : At 0xAF16 0xF9 t.core) (hnb : gfxBlink t.p.ram = false)
    (k : Nat) (hk : ∀ j, j < k → pcAt t j ≠ 0xEFC6) (hkk : pcAt t k = 0xEFC6)
    (hbad : (Plan.Mach.run k t).p.bad = false) (hcode : Code Slice.rom (Plan.Mach.run k t).p)
    (hnmi : (Plan.Mach.run k t).ctrl &&& 0x80 = 0) : Q1 t.core (Plan.Mach.run k t).core := by
  have hc : Code Slice.rom t.p := hat.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hat.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_gfx
  obtain ⟨j, a', x', y', s', p', c', R, he, hI', h7, h8, h9, hst, hR⟩ := gfx_call 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.2.2 (Nat.le_of_ble_eq_true rfl)) hI hnb
  rw [← plain_eta' t.p hat.pc hat.sp, runTo_at 0xEFC6 (j + 0) _ rfl] at he
  have hp' := post_of_call t he rfl hat.bad hk hkk
  have hp'' : (Plan.Mach.run k t).core.p = _ := hp'
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hp'']
  · simpa using hI'
  · exact h7
  · exact h8
  · exact h9
  · exact hst
  · exact hR

theorem segP1 : SegOk (fun c => At 0xAF16 0xF9 c ∧ gfxBlink c.p.ram = false)
    (fun a => !(TP1a.at a).isEmpty || !(TP1b.at a).isEmpty) 0xEFC6 Q1 := by
  have ha := checkP1a_ok
  have hb := checkP1b_ok
  simp only [checkP1a, checkP1b, Bool.and_eq_true, beq_iff_eq] at ha hb
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, -⟩, -⟩ := ha
  obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, -⟩, -⟩ := hb
  refine seg_or (A := fun c => c.p.ram 0x79E = 0) (B := fun c => c.p.ram 0x79E ≠ 0) ?_ ?_ (fun c _ => Classical.em _)
  · refine seg_of_box a1 (fun a h => by simp [Config.C.exitFn, a2, h]) a3 a4
      (fun c ⟨⟨hat, _⟩, h0⟩ => ⟨hat.code, hat.nmiOff, box_holds' hat ?_⟩) ?_
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; simp [VS.mem, h0]
    · intro δ _ t ⟨⟨hat, hnb⟩, _⟩ k hk hkk hbad hcode hnmi
      exact post1 δ t hat hnb k hk hkk hbad hcode hnmi
  · refine seg_of_box b1 (fun a h => by simp [Config.C.exitFn, b2, h]) b3 b4
      (fun c ⟨⟨hat, hnb⟩, h0⟩ => ⟨hat.code, hat.nmiOff, box_holds' hat ?_⟩) ?_
    · have h9 : c.p.ram 0x09 &&& 1 = 0 := by
        simp only [gfxBlink, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hnb
        exact hnb.resolve_left h0
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact evens_mem h9
      · exact nz_mem h0
    · intro δ _ t ⟨⟨hat, hnb⟩, _⟩ k hk hkk hbad hcode hnmi
      exact post1 δ t hat hnb k hk hkk hbad hcode hnmi

/-! ## `$EFC6` → `$AF19` -/

theorem decN : checkM Smb.Slice.rom cfgN.exitFn cfgN.protFn G0 TN = true ∧ cfgN.exit = [0xAF19] ∧
    entryIn G0 TN eN = true ∧ allBoxes TN segBoxOk = true ∧ domG TN = true ∧
    (TN.at 0xAF19).all (fun b => b.s == 0xF9) = true := by
  have h := checkN_ok
  simp only [checkN, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem decS : checkM Smb.Slice.rom cfgS.exitFn cfgS.protFn G0 TS = true ∧ cfgS.exit = [0xAF19] ∧
    entryIn G0 TS eS = true ∧ allBoxes TS segBoxOk = true ∧ domG TS = true ∧
    (TS.at 0xAF19).all (fun b => b.s == 0xF9) = true := by
  have h := checkS_ok
  simp only [checkS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

/-- The precondition of the non-blink pieces, with the swim flag `sw`. -/
def PreG (sw : Bool) (c : Plan.Core) : Prop :=
  At 0xAF16 0xF9 c ∧ gfxBlink c.p.ram = false ∧ gfxSwim c.p.ram = sw ∧ c.p.ram 0x6E4 = 4 ∧ c.p.ram 0x711 = 0

/-- Phase 1's end carries the entry's `$6E4` and `$711`. -/
theorem q1_keep {c c' : Plan.Core} (hq : Q1 c c') {i : UInt16} (h : p1Free i = false) (hw : gfxW.contains i = false) :
    c'.p.ram i = c.p.ram i := by
  rw [hq.2.2.2.2.2 i h, gfxApply_keep _ hw]

theorem mem1 {v w : UInt8} (h : v = w) : (VS.set [w]).mem v = true := by simp [VS.mem, h]

theorem seg_comp_gfx {sw : Bool} {T : Table} {cfg : Config.C}
    (h₂ : SegOk (fun c => At 0xEFC6 c.p.regs.s c ∧ c.p.ram 0x07 = 4 ∧ c.p.ram 0x1F8 = 0x18 ∧ c.p.ram 0x1F9 = 0xAF ∧
        stk1 sw c.p.regs.s c.p.ram = true ∧ c.p.ram 0x6E4 = 4 ∧ c.p.ram 0x711 = 0)
      (fun a => !(T.at a).isEmpty) 0xAF19
      (fun c c' => At 0xAF19 0xF9 c' ∧ ∀ i, cfg.protFn i = true → c'.p.ram i = c.p.ram i))
    (hprot : (List.range 0x800).all (fun n => GfxOut n.toUInt16 || cfg.protFn n.toUInt16) = true) :
    SegOk (PreG sw) (fun a => ((!(TP1a.at a).isEmpty || !(TP1b.at a).isEmpty) || a == 0xEFC6) || !(T.at a).isEmpty)
      0xAF19 GfxPost := by
  have ha := checkP1a_ok
  have hb := checkP1b_ok
  simp only [checkP1a, checkP1b, Bool.and_eq_true] at ha hb
  have e1 : (!(TP1a.at 0xAF19).isEmpty || !(TP1b.at 0xAF19).isEmpty) = false := by
    simp [ha.2, hb.2]
  have h₁ := seg_pre segP1 (P' := PreG sw) (fun c h => ⟨h.1, h.2.1⟩)
  refine seg_mono (seg_comp h₁ h₂ ?_ e1 (by decide)) (fun _ h => h) ?_
  · rintro c c' ⟨-, -, hsw, h6, h7⟩ hq
    refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, by rw [← hsw]; exact hq.2.2.2.2.1, ?_, ?_⟩
    · rw [q1_keep hq (by decide) (by decide)]; exact h6
    · rw [q1_keep hq (by decide) (by decide)]; exact h7
  · rintro c c'' - ⟨c', hq, hat, hfr⟩
    refine ⟨hat, fun i hi ho => ?_⟩
    rw [hfr i (prot_of hprot hi ho), hq.2.2.2.2.2 i (p1Free_out ho)]

theorem segN : SegOk (PreG false)
    (fun a => ((!(TP1a.at a).isEmpty || !(TP1b.at a).isEmpty) || a == 0xEFC6) || !(TN.at a).isEmpty) 0xAF19 GfxPost := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := decN
  refine seg_comp_gfx (seg_af19 h1 h2 h3 h4 h6 fun c ⟨hat, h7, h8, h9, hst, h6, h11⟩ => ?_) protN_ok
  simp only [stk1, Bool.cond_false, Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨⟨hs, a6⟩, a7⟩ := hst
  have hat' : At 0xEFC6 0xF5 c := { hat with sp := hs }
  refine ⟨hat.code, hat.nmiOff, box_holds' hat' ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem1 h7
  · exact mem1 a6
  · exact mem1 a7
  · exact mem1 h8
  · exact mem1 h9
  · exact mem1 h6
  · exact mem1 h11

theorem segS : SegOk (PreG true)
    (fun a => ((!(TP1a.at a).isEmpty || !(TP1b.at a).isEmpty) || a == 0xEFC6) || !(TS.at a).isEmpty) 0xAF19 GfxPost := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := decS
  refine seg_comp_gfx (seg_af19 h1 h2 h3 h4 h6 fun c ⟨hat, h7, h8, h9, hst, h6, h11⟩ => ?_) protS_ok
  simp only [stk1, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨⟨⟨⟨hs, a4⟩, a5⟩, a6⟩, a7⟩ := hst
  have hat' : At 0xEFC6 0xF3 c := { hat with sp := hs }
  refine ⟨hat.code, hat.nmiOff, box_holds' hat' ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem1 h7
  · exact mem1 a4
  · exact mem1 a5
  · exact mem1 a6
  · exact mem1 a7
  · exact mem1 h8
  · exact mem1 h9
  · exact mem1 h6
  · exact mem1 h11

/-! ## Staged form -/

theorem cond_app {b : Bool} {f g : Ram} {i : UInt16} : (bif b then f else g) i = bif b then f i else g i := by
  cases b <;> rfl

theorem gfxApply_respM : RespM gfxApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [gfxApply, gfxBlink, gfxSize, gfxProc, gfxAnim, cond_app, Ram.set, e 0x79E mc, e 0x09 mc, e 0x0E mc, e 0x70B mc,
    e 0x1D mc, e 0x9F mc, e 0x704 mc, e 0x782 mc, e 0x70D mc, e 0x0A mc, e 0x714 mc, e 0x57 mc, e 0x0C mc,
    e 0x700 mc, e 0x45 mc, e 0x33 mc, e 0x781 mc, e 0x70C mc, e 0x3AD mc, e i hi]

theorem gfx_stage {Inv C : Ram → Prop} {D : UInt16 → Bool} {r : Ram}
    (h : SegOk (fun c => At 0xAF16 0xF9 c ∧ C c.p.ram) D 0xAF19 GfxPost)
    (hD : ∀ x, D x = true → dV [0xAF16, 0xAF19] x = true) (hK : GfxKeeps Inv)
    (hC : ∀ x, AgreeM x r → Inv x → C x) : StSeg Inv r 0xAF16 0xF9 (gfxApply r) 0xAF19 0xF9 := by
  unfold StSeg Run
  refine seg_mono (P := Stage Inv r 0xAF16 0xF9) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := h δ t ⟨hp.here, hC _ hp.agree hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hfr⟩ := hq e
  refine ⟨hat, fun i hi => ?_, hK _ _ hp.inv hfr, ?_⟩
  · rw [hfr i (Mcell_lt hi) (mcell_out hi)]; exact gfxApply_respM _ _ hp.agree i hi
  · intro e he
    have ef : frameS 0xF9 = [(0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    have he' := he
    rw [ef] at he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl <;>
    · rw [hfr _ (by decide) (by decide), gfxApply_keep _ (by decide)]; exact hp.frm _ he

theorem blink_congr {x r : Ram} (h : AgreeM x r) : gfxBlink x = gfxBlink r := by
  simp only [gfxBlink, h 0x79E mc, h 0x09 mc]

theorem swim_congr {x r : Ram} (h : AgreeM x r) : gfxSwim x = gfxSwim r := by
  simp only [gfxSwim, h 0x0E mc, h 0x70B mc, h 0x704 mc, h 0x1D mc]

theorem dom_B : ∀ x, (!(TB.at x).isEmpty) = true → dV [0xAF16, 0xAF19] x = true :=
  fun _ h => dV_of_okG (okG_of_dom decB.2.2.2.2.1 h)

theorem dom_P2 {T : Table} (hT : domG T = true) :
    ∀ x, (((!(TP1a.at x).isEmpty || !(TP1b.at x).isEmpty) || x == 0xEFC6) || !(T.at x).isEmpty) = true →
      dV [0xAF16, 0xAF19] x = true := by
  have ha := checkP1a_ok
  have hb := checkP1b_ok
  simp only [checkP1a, checkP1b, Bool.and_eq_true] at ha hb
  intro x h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact dV_of_okG (okG_of_dom ha.1.2 (by simpa using h))
  · exact dV_of_okG (okG_of_dom hb.1.2 (by simpa using h))
  · subst h; decide
  · exact dV_of_okG (okG_of_dom hT (by simpa using h))

/-- **`Segs.gfx`**: `PlayerGfxHandler` as a staged segment, for every device. -/
theorem done_gfx {Inv : Ram → Prop} (hK : GfxKeeps Inv) (hI : ∀ x, Inv x → x 0x6E4 = 4 ∧ x 0x711 = 0) :
    ∀ r, StSeg Inv r 0xAF16 0xF9 (gfxApply r) 0xAF19 0xF9 := by
  intro r
  cases hb : gfxBlink r
  · cases hs : gfxSwim r
    · exact gfx_stage (C := fun x => gfxBlink x = false ∧ gfxSwim x = false ∧ x 0x6E4 = 4 ∧ x 0x711 = 0)
        segN (dom_P2 decN.2.2.2.2.1) hK
        (fun x ha hx => ⟨(blink_congr ha).trans hb, (swim_congr ha).trans hs, hI x hx⟩)
    · exact gfx_stage (C := fun x => gfxBlink x = false ∧ gfxSwim x = true ∧ x 0x6E4 = 4 ∧ x 0x711 = 0)
        segS (dom_P2 decS.2.2.2.2.1) hK
        (fun x ha hx => ⟨(blink_congr ha).trans hb, (swim_congr ha).trans hs, hI x hx⟩)
  · exact gfx_stage (C := fun x => gfxBlink x = true) segB dom_B hK
      (fun x ha _ => (blink_congr ha).trans hb)

end Smb.Sim.Gfx

import Smb.Level.Play.Cuts
import Smb.Level.Play.Handler
import Smb.Level.Move
import Smb.Level.Push
import Smb.Level.Fall

/-!
# Frames in which Mario is in normal control

`moveJoint`: from his routine at `$B0E9` to the background collision at `$B15A`. A small table of the area shows that the
stretch is safe and what it writes; `Thru.move` gives the value of every cell of the game. Both are about the same state,
the first one at `$B15A` (`Thru.join`). `pushJoint`: the push out of a wall.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach

/-- **Two facts about the first visit to `b`.** The next instruction must leave the buffers' limits alone, so that the run
can be looked at one step further. -/
theorem Thru.join {S : Spec} {V V' : List UInt16} {c : Plan.Core} {Q Q' : Plan.Core → Prop} {b : UInt16}
    (h : Thru S (b :: V) c Q) (hq : ∀ c', Q c' → c'.p.regs.pc = b) (h' : Thru S V' c Q') (hb : b ∈ V')
    (hq' : ∀ c', Q' c' → c'.p.regs.pc = b)
    (nx : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), Q t.core → S.ok t.p.ram = true → S.ok (Plan.Mach.run 1 t).p.ram = true) :
    Thru S (b :: V) c fun c' => Q c' ∧ Q' c' := by
  intro δ _ t e k hk
  refine (h δ t e k hk).imp_right fun ⟨m, hm, sm, q⟩ => ⟨m, hm, sm, q, ?_⟩
  have pcm : pcAt t m = b := hq _ q
  have cl : S.Clean t (m + 1) := fun i hi => by
    rcases Nat.lt_or_ge m i with h | h
    · obtain rfl : i = m + 1 := by omega
      rw [mach_run_add]; exact nx δ _ q (hk m hm)
    · exact hk i (by omega)
  rcases h' δ t e (m + 1) cl with ⟨s, _⟩ | ⟨m', hm', s, q'⟩
  · exact absurd (pcm ▸ hb) (s.before m (by omega)).2.2
  · have pcm' : pcAt t m' = b := hq' _ q'
    rcases (by omega : m' < m ∨ m' = m ∨ m' = m + 1) with h | rfl | rfl
    · exact absurd (pcm' ▸ List.mem_cons_self) (sm.before m' h).2.2
    · exact q'
    · exact absurd (pcm ▸ hb) (s.before m (by omega)).2.2

namespace Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other MS ms_step)

/-! ## A stretch of a frame with its own table -/

/-- Checked by running it: from every state at `pc` with stack pointer `s` in which `pre` holds, to `end_`, with no other
way out. It writes only the cells `w`. -/
def Area.stretchOk (A : Area) (hints : String) (pc end_ : UInt16) (s : UInt8) (pre : Cells) (w : List (UInt16 × UInt16)) : Bool :=
  let e : Box := { extEntry pc s with cells := pre }
  let o := parseOpts (A.text ++ hints)
  let c := Config.parse o.2
  let o := { o.1 with ext := [], loose := [] }
  let f := { c.cfg Slice.rom A.G c.track with widenAfter := 400 }
  let ps := build (solve { f with exit := fun a => a == end_ } o [e]) o Slice.rom [e] [end_] s []
  A.limitsOk && allOk (stepM (end_ :: V) A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le A.G e) && p.exits.all (fun b => b.pc == end_ && b.s == s && b.p.sub (.set flags)) &&
   p.aborts.isEmpty && (List.range 0x800).all (fun a => inRanges w a.toUInt16 || p.prot a.toUInt16) &&
   (p.keeps ++ p.owns).all (· < A.rels.size) && (List.range A.rels.size).all (p.keeps ++ p.owns).contains)

/-- How it ends. -/
structure Area.Across (A : Area) (end_ : UInt16) (s : UInt8) (w : List (UInt16 × UInt16)) (r : Ram) (c : Plan.Core) : Prop where
  here : At end_ s c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : A.Mem c.p.ram
  same : ∀ a, a < 0x800 → inRanges w a = false → c.p.ram a = r a

theorem Area.stretch {A : Area} {hints : String} {pc end_ : UInt16} {s : UInt8} {pre : Cells} {w : List (UInt16 × UInt16)}
    (hp : A.stretchOk hints pc end_ s pre w = true) {c : Plan.Core} (h : At pc s c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (hpre : ∀ d ∈ pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec (end_ :: V) c (A.Across end_ s w c.p.ram) := by
  simp only [Area.stretchOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨⟨hl, hall⟩, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with cells := pre } c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, hr⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hex x hx
    refine ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hx; exact absurd hx List.not_mem_nil

/-! ## The movement -/

/-- What the movement theorem needs of the state at `$B0E9`. -/
structure Steady (r : Ram) : Prop where
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  walks : Walks (msPreApply (Smb.Model.Play.ctrlInApply r))

/-- The stretch writes only its cells, and if the state is steady it is the movement function. Mario is dry here, and on no
springboard. -/
structure Stepped (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges moveRanges a = false → r' a = r a
  dry : Fall.Dry r
  agree : Steady r → AgreeM r' (moveRam r)

def Area.moveOk (A : Area) (hints : String) : Bool :=
  A.stretchOk hints 0xB0E9 0xB15A 0xF7 [(0x0E, .set [8])] moveRanges && (gAt A.G 0x778).sub S778 &&
    isZero (gAt A.G 0x704) && isZero (gAt A.G 0x70E) &&
    (List.range A.rels.size).any fun n => A.rels[n]!.buf

theorem watch_spec (A : Area) : Watch A.spec := fun r r' h => by
  show A.evOut r' = A.evOut r
  unfold Area.evOut
  rw [h 0x770 (by decide), h 0x772 (by decide), h 0x75F (by decide), h 0x75C (by decide), h 0x0E (by decide)]

/-- The instruction at `$B15A`, a `jsr`, leaves the buffers' limits alone. -/
theorem jsr_ok {δ : Type} [Device δ] (t : Plan.Mach δ) (h : At 0xB15A 0xF7 t.core) (ok : cleanRam t.p.ram = true) :
    cleanRam (Plan.Mach.run 1 t).p.ram = true := by
  have hb : romB 0xB15A = 0x20 ∧ romB 0xB15B = 0x64 ∧ romB 0xB15C = 0xDC := by native_decide
  have B {a : UInt16} {v : UInt8} (hr : romB a = v) (ha : 0x8000 ≤ a) : t.p.prg (a &&& 0x7FFF) = v := (h.code a ha).trans hr
  have ms : MS t.p.prg t ⟨0xB15A, t.p.regs.a, t.p.regs.x, t.p.regs.y, 0xF7, t.p.regs.p⟩ t.p.ram := by
    refine ⟨?_, rfl, rfl, h.bad, h.nmiOff⟩
    have e1 : t.p.regs.pc = 0xB15A := h.pc
    have e2 : t.p.regs.s = 0xF7 := h.sp
    generalize t.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  have st := (ms_step ms (Ins.jsr (b := 0x64) (c := 0xDC) (n := 0xDC64) (u := 0xB1) (v := 0x5C) ⟨by decide, by decide, by decide⟩ h.i
    (B hb.1 (by decide)) (B hb.2.1 (by decide)) (B hb.2.2 (by decide)) (by decide) (by decide) (by decide) (by decide))).1
  have e : (Plan.Mach.run 1 t).p.ram = _ := st.ram
  have k {i : UInt16} (h1 : i ≠ stack 0xF7) (h2 : i ≠ stack (0xF7 - 1)) : (Plan.Mach.run 1 t).p.ram i = t.p.ram i := by
    rw [e]; exact (upd_other _ _ _ _ h2).trans (upd_other _ _ _ _ h1)
  unfold cleanRam at ok ⊢
  rw [k (i := 0x300) (by decide) (by decide), k (i := 0x340) (by decide) (by decide), k (i := 0x770) (by decide) (by decide),
    k (i := 0x772) (by decide) (by decide)]
  exact ok

def moveRows : List Rows := [[(0x778, S778)]]
theorem moveRows_still : stillRows moveRows = true := by native_decide

theorem Area.move {A : Area} {hints : String} (hl : A.limitsOk = true) (hp : A.moveOk hints = true) {c : Plan.Core} (h : At 0xB0E9 0xF7 c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h8 : c.p.ram 0x0E = 8) (hs : FrameOk 0xF7 c.p.ram) (m : A.Mem c.p.ram) :
    Thru A.spec V c fun c' => A.Across 0xB15A 0xF7 moveRanges c.p.ram c' ∧ Stepped c.p.ram c'.p.ram := by
  simp only [Area.moveOk, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨hst, h778⟩, h704⟩, h70E⟩, n, hn, hb⟩ := hp
  have dry : Fall.Dry c.p.ram := ⟨zero_mem h704 (m.glob _), zero_mem h70E (m.glob _)⟩
  have table := Area.stretch hst h hf (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, h8]) m
  by_cases w : Steady c.p.ram
  · have val := Thru.move (S := A.spec) (ks := moveRows) (c := c) w.walks w.state (watch_spec A) moveRows_still (m.quiet hl)
      ⟨h, fun _ _ => rfl, ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => by
        rw [List.mem_singleton.1 hd]; exact VS.sub_sound h778 (m.glob 0x778)⟩, (m.rel n hn).2 hb⟩, hs⟩
    refine ((table.join (fun _ q => q.here.pc) val (by decide) (fun _ q => q.here.pc) fun δ _ t q ok =>
      jsr_ok t q.here ok).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    exact fun c' ⟨q, v⟩ => ⟨q, q.same, dry, fun _ => v.agree⟩
  · exact (table.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' q => ⟨q, q.same, dry, fun s => absurd s w⟩

/-- What the box behind a cut keeps of the box before it. -/
theorem keep_cells {x : Box} {r r' : Ram} {f : UInt16 → Bool} (h : ∀ d ∈ x.cells, d.2.mem (r d.1) = true)
    (hs : ∀ a, f a = false → r' a = r a) : ∀ d ∈ x.cells.filter (fun c => !f c.1), d.2.mem (r' d.1) = true := fun d hd => by
  obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
  rw [hs _ (by simpa using hn)]; exact h d hd

def moveJoint (A : Area) (hl : A.limitsOk = true) {hints : String} (hp : A.moveOk hints = true) : Joint A where
  cut := moveCut A.G
  eff := Stepped
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [moveCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, hc⟩, hlt⟩ := hpre
    have val {a : UInt16} {u : UInt8} (h : (a, VS.set [u]) ∈ (0x0E, VS.set [8]) :: moveStack) : c.p.ram a = u := by
      simpa [VS.mem] using VS.sub_sound (hc _ h) (known_mem hh a)
    have fl := mem_flags _ (VS.sub_sound hpf hh.p)
    refine (A.move hl hp ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩ fl (val (by simp)) ?_ f.mem).mono ?_
    · intro e he
      have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [moveStack])
    rintro c' ⟨q, st⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, q.here.code, q.here.nmiOff, ?_, q.mem⟩, st, fun a ha => q.same a ?_ ?_⟩
    · refine ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_, q.mem.glob, fun _ _ => rfl⟩
      intro d hd
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [q.same _ (by simpa using hlt d hd) (by simpa using hn)]; exact hh.cells d hd
    · revert a; decide
    · revert a; decide

/-! ## The mark -/

def markJoint (A : Area) (hl : A.limitsOk = true) : Joint A where
  cut := markCut
  eff r r' := r' = r
  sound := fun {x c} _ _ f _ => Thru.here f.hold.bad (f.mem.quiet hl) ⟨⟨x, List.mem_singleton.2 rfl, f⟩, rfl, fun _ _ => rfl⟩

/-! ## The push -/

/-- Nothing is known about the cells that the push writes, but for his speed, for which 0 is allowed. -/
def Area.pushOk (A : Area) : Bool :=
  A.free [0, 0x6D, 0x86, 0x785] && (gAt A.G 0x57).mem 0 &&
    A.rels.all fun r => !r.cells.contains 0x57 || (!r.buf && r.rows.all fun row => row.all fun e => e.1 != 0x57 || e.2.mem 0)

theorem Area.Mem.pushed {A : Area} (hl : A.limitsOk = true) (hf : A.pushOk = true) {r r' : Ram} (m : A.Mem r) (p : Push.Pushed r r') :
    A.Mem r' := by
  simp only [Area.pushOk, Bool.and_eq_true] at hf
  obtain ⟨⟨hfree, h0⟩, hrel⟩ := hf
  have sp : r' 0x57 = r 0x57 ∨ r' 0x57 = 0 := p.2.imp (·.1) (·.1)
  -- first the other cells, then the speed
  let x : Ram := fun i => if i = 0x57 then r 0x57 else r' i
  have mx : A.Mem x := m.write hl hfree (by decide) fun a ha => by
    by_cases h : a = 0x57
    · subst h; rfl
    · refine (ite_eq_right h).trans (p.1 a fun hm => ?_)
      simp only [Push.pushed, List.mem_cons, List.not_mem_nil, or_false] at hm ha
      rcases hm with h' | h' | h' | h' | h' <;> simp_all
  have ex {i : UInt16} (h : i ≠ 0x57) : r' i = x i := (ite_eq_right h).symm
  rcases sp with sp | sp
  · have : r' = x := funext fun i => by
      by_cases h : i = 0x57
      · subst h; exact sp
      · exact ex h
    rw [this]; exact mx
  · refine ⟨(env hl).keep _ _ (fun a ha => ex (by revert a; decide)) mx.base, fun a => ?_, fun n hn => ?_⟩
    · by_cases h : a = 0x57
      · subst h; rw [sp]; exact h0
      · rw [ex h]; exact mx.glob a
    · by_cases hc : A.rels[n]!.cells.contains 0x57 = true
      · have k := (Array.all_eq_true.1 hrel) n hn
        rw [← getElem!_pos A.rels n hn, hc] at k
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at k
        obtain ⟨⟨row, hm, h⟩, _⟩ := mx.rel n hn
        refine ⟨⟨row, hm, fun e he => ?_⟩, fun hb => by rw [k.1] at hb; cases hb⟩
        by_cases h' : e.1 = 0x57
        · rw [h', sp]; exact (k.2 row hm e he).resolve_left fun q => q h'
        · rw [ex h']; exact h e he
      · refine relOk_congr (fun a ha => ex fun h => hc ?_) (mx.rel n hn)
        subst h; simpa using ha

def pushJoint (A : Area) (hl : A.limitsOk = true) (hf : A.pushOk = true) : Joint A where
  cut := pushCut
  eff := Push.Pushed
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    have fl := mem_flags _ (VS.sub_sound hpre hh.p)
    refine (Push.push (S := A.spec) (V := V) (s := x.s) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp⟩ fl (by decide)
      fun m hm => Area.quiet_keep (f.mem.quiet hl) (fun a ha => hm a (by revert a; decide))).mono ?_
    rintro c' ⟨a, x', y, q, m, I, h3, _, eff⟩
    have m' : A.Mem c'.p.ram := by rw [I.ram]; exact f.mem.pushed hl hf eff
    refine ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [I.prg]; exact f.code i hi, I.nmi, ?_, m'⟩, by rw [I.ram]; exact eff, fun a ha => ?_⟩
    · refine ⟨by rw [I.regs], by rw [I.regs], rfl, rfl, rfl, by rw [I.regs]; exact flags_mem _ h3, by rw [I.regs]; exact Ins.irq h3,
        I.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [I.ram, eff.1 d.1 ?_]
      · exact hh.cells d hd
      · intro h
        simp only [Push.pushed, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> rw [h] at hn <;> exact absurd hn (by decide)
    · rw [I.ram]; exact eff.1 a (by revert a; decide)

end Play
end Smb.Level

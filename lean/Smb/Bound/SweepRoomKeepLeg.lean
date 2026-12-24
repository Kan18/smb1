import Smb.Bound.SweepRoomKeep
import Smb.Bound.SweepRoomKeep0
import Smb.Bound.SweepRoomKeep1
import Smb.Bound.SweepRoomKeep2
import Smb.Bound.SweepRoomKeep3
import Smb.Bound.SweepRoomLeg

/-!
# What the load of the bonus room leaves alone

`row_keeps`: a handler run from a mask of the load leaves the cells of `spared` as they are and `$0E` at 0 or 7, or it takes one off
the game timer and gives control (`$0E = 8`).
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- The cells of `spared` are as in `r`. -/
def Spared (r r' : Ram) : Prop := ∀ a ∈ spared, r' a = r a

/-- As `Spared`, but the count is one lower. -/
structure Took (r r' : Ram) : Prop where
  same : ∀ a ∈ spared, a ≠ 0x7F8 → a ≠ 0x7F9 → a ≠ 0x7FA → r' a = r a
  digits : Decimal r'
  one : Play.count r = Play.count r' + 1

theorem Spared.count {r r' : Ram} (h : Spared r r') : Play.count r' = Play.count r := by
  unfold Play.count; rw [h 0x7F8 (by decide), h 0x7F9 (by decide), h 0x7FA (by decide)]

theorem Spared.decimal {r r' : Ram} (h : Spared r r') (d : Decimal r) : Decimal r' :=
  ⟨by rw [h _ (by decide)]; exact d.hundreds, by rw [h _ (by decide)]; exact d.tens, by rw [h _ (by decide)]; exact d.ones⟩

theorem Spared.trans {r s u : Ram} (h : Spared r s) (h' : Spared s u) : Spared r u := fun a ha => (h' a ha).trans (h a ha)

theorem holding_spares (r : Ram) : Holding spares (Spared r) := by
  intro _ _ t n hc hs k J a ha
  exact (writes_step hc hs k a (by simpa using ha)).trans (J a ha)

theorem idle_mem {r : Ram} (z : ∀ a ∈ span 0x7A2 5, r a = 0) {a : UInt16} {t : VS} (h : (a, t) ∈ idle) : t.mem (r a) = true := by
  obtain ⟨b, hb, e⟩ := List.mem_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp [VS.mem, z b hb]

theorem spared_cells : spared.all (fun a => decide (a < 0x800) && !soundCells.contains a) = true := by native_decide
theorem idle_spared : (span 0x7A2 5).all spared.contains = true := by native_decide
theorem spared_takes : spared.all (fun a => !takes a || a == 0x7F8 || a == 0x7F9 || a == 0x7FA) = true := by native_decide
theorem hearing : falling.ext = #[] ∧ falling.ev = [3] := ⟨rfl, rfl⟩

/-! ## One off the timer -/

theorem tens_is : tens = tenSet := rfl
theorem digits_is (n : Nat) : digits n = digitsOf n := rfl

theorem top_mem (a : UInt16) (v : UInt8) : (gAt (Array.replicate 0x800 VS.top) a).mem v = true := by
  simp only [gAt, Array.getD]
  split
  · simp [VS.mem]
  · rfl

theorem between_g (pc : UInt16) (p : VS) (g : Global) : (between pc p g).g = g := by cases g; rfl

section
attribute [local irreducible] paint takeCells modifiers digits tens forget between
theorem take_g (n : Nat) : (takeNode n).g = paint (Array.replicate 0x800 VS.top) (takeCells ++ digits n) := by
  unfold takeNode
  exact between_g _ _ _
theorem taken_g (n : Node) : (taken n).g = paint n.g (forget [0x133, 0x1F6, 0x1F7, 0x7F5, 0x7F6, 0x7F7] ++ modifiers ++
    [(0x7F8, tens), (0x7F9, tens), (0x7FA, tens)]) := by
  unfold taken
  exact between_g _ _ _
end

theorem taken_keys (a : UInt16) (h : takes a = true) : ∃ t, (a, t) ∈ forget [0x133, 0x1F6, 0x1F7, 0x7F5, 0x7F6, 0x7F7] ++ modifiers ++
    [(0x7F8, tens), (0x7F9, tens), (0x7FA, tens)] := by
  have all : ((List.range 0x800).all fun i => !takes i.toUInt16 || (forget [0x133, 0x1F6, 0x1F7, 0x7F5, 0x7F6, 0x7F7] ++ modifiers ++
    [(0x7F8, tens), (0x7F9, tens), (0x7FA, tens)]).any fun c => c.1 == i.toUInt16) = true := by native_decide
  have low : a < 0x800 := by
    revert h; unfold takes; bv_decide
  have := List.all_eq_true.1 all a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 low))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h, Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨c, hc, e⟩ := this
  obtain rfl := beq_iff_eq.1 e
  exact ⟨c.2, hc⟩

theorem taking {e : Plan.Core} {m : Node} (code : Code cart e.p) (off : e.ctrl &&& 0x80 = 0) (fit : Fits m e.p) (pc : m.reg.pc = 0xB78B)
    (door : takeDoor m = true) (dec : Decimal e.p.ram) :
    Reach e fun d => Code cart d.p ∧ d.ctrl &&& 0x80 = 0 ∧ Fits (taken m) d.p ∧ (∀ a, takes a = false → d.p.ram a = e.p.ram a) ∧
      Decimal d.p.ram ∧ Play.count e.p.ram = Play.count d.p.ram + 1 := by
  simp only [takeDoor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at door
  obtain ⟨⟨⟨⟨_, sp⟩, pr⟩, cells⟩, some⟩ := door
  obtain ⟨n, hn, lt⟩ : ∃ n, Play.count e.p.ram = n + 1 ∧ n < 999 := by
    have h1 : e.p.ram 0x7F8 ≠ 0 := fit.ne some
    have h2 : (e.p.ram 0x7F8).toNat ≠ 0 := fun x => h1 (UInt8.toNat_inj.1 x)
    obtain ⟨d1, d2, d3⟩ := dec
    rw [UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl] at d1 d2 d3
    refine ⟨Play.count e.p.ram - 1, ?_, ?_⟩ <;> unfold Play.count <;> omega
  have ok := List.all_eq_true.1 RoomLoad.takesKept n (List.mem_range.2 lt)
  simp only [takeOk, Bool.and_eq_true] at ok
  have start : Fits (takeNode (n + 1)) e.p := by
    refine ⟨fit.pc.trans pc, fit.sp.trans sp, rfl, rfl, rfl, VS.sub_sound pr fit.p, fit.i, fit.bad, by simp [Node.view], fun a => ?_, by simp⟩
    rw [take_g]
    refine paint_mem (fun t ht => ?_) fun _ => top_mem a _
    rcases List.mem_append.1 ht with ht | ht
    · exact VS.sub_sound (cells _ ht) (fit.glob a)
    · exact (digitsOf_iff (n := n + 1) (by omega)).2 ⟨dec, hn⟩ (a, t) ht
  refine (Reach.halt (J := fun r => ∀ a, takes a = false → r a = e.p.ram a) ok.2 (fun m h => ?_) (holding_writes e.p.ram) code off start fun _ _ => rfl).mono ?_
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1
  rintro d ⟨code', off', J, x, h, f, stop⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, sp'⟩, pr'⟩, cells'⟩ := h
  have at_ {c : UInt16 × VS} (hc : c ∈ takeCells ++ digits (n + 1 - 1)) : c.2.mem (d.p.ram c.1) = true := VS.sub_sound (cells' c hc) (f.glob c.1)
  obtain ⟨dec', hn'⟩ := (digitsOf_iff (n := n) (by omega)).1 fun c hc => at_ (List.mem_append_right _ hc)
  refine ⟨code', off', ⟨f.pc.trans (List.mem_singleton.1 stop), f.sp.trans sp', rfl, rfl, rfl, VS.sub_sound pr' f.p, f.i, f.bad,
    by simp [Node.view], fun a => ?_, by simp⟩, J, dec', by omega⟩
  rw [taken_g]
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨_, _, e⟩ := List.mem_map.1 ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj e
        rfl
      · exact at_ (c := (a, t)) (List.mem_append_left _ (List.mem_append_right _ ht))
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ten_mem.2 dec'.hundreds
      · exact ten_mem.2 dec'.tens
      · exact ten_mem.2 dec'.ones
  · rw [J a (Bool.eq_false_iff.2 fun h => (taken_keys a h).elim no)]
    exact fit.glob a

/-! ## A run from a mask -/

/-- What a run of the load leaves, from RAM `r`. -/
def Fell (r r' : Ram) : Prop := (Spared r r' ∧ (r' 0x0E = 0 ∨ r' 0x0E = 7)) ∨ (Took r r' ∧ r' 0x0E = 8)

theorem waits_mem {n : Node} (h : waits n = true) {r : Plain} (f : Fits n r) : r.ram 0x0E = 0 ∨ r.ram 0x0E = 7 := by
  simpa [VS.mem] using VS.sub_sound h (f.glob 0x0E)

theorem row_keeps {n : Node} (ok : rowKeeps n = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits n c.p)
    (z : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0) (dec : Decimal c.p.ram) {k : Nat} {d : Plan.Core} (t : Tick pipeSpec c k d) :
    Fell c.p.ram d.p.ram := by
  simp only [rowKeeps, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ent, still⟩, _⟩, ok⟩ := ok
  refine pieces_end (E := Fell c.p.ram) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) t
  have start : Fits (idled n.g) d.p := b.fits fun a => paint_mem (fun t ht => idle_mem z ht) fun _ => fit.glob a
  have self : Spared c.p.ram d.p.ram := fun a _ => by rw [b.ram]
  split at ok
  · refine (Reach.halt ok (fun m h => ?_) (holding_spares c.p.ram) b.here.code b.here.nmiOff start self).bind ?_
    · simp only [Bool.and_eq_true] at h; exact h.1.1
    rintro e ⟨codeE, offE, J, m, h, f, _⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, door⟩, next⟩ := h
    rw [falling_door] at door
    obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears codeE offE door
    refine (hear falling_hear hearing.1 hearing.2 h1 h2 h3 h4 h5).bind fun x H => ?_
    have J' : Spared c.p.ram x.p.ram := fun a ha => by
      have s := List.all_eq_true.1 spared_cells a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at s
      exact (H.same a s.1 s.2).trans (J a ha)
    refine (Reach.halt next (fun m h => ?_) (holding_spares c.p.ram) H.here.code H.here.nmiOff (H.fits size f.glob) J').bind ?_
    · split at h
      · simp only [back, Bool.and_eq_true] at h; exact h.1.2
      · simp only [Bool.and_eq_true] at h; exact h.1.1
    rintro y ⟨codeY, offY, K, m, h, g, stop⟩
    split at h
    · rename_i pc
      simp only [Bool.and_eq_true] at h
      exact Reach.here g.bad (g.quiet (by have := h.1; simp only [back, Bool.and_eq_true] at this; exact this.2))
        (ends_at codeY g (beq_iff_eq.1 pc) h.1 (.inl ⟨K, waits_mem h.2 g⟩))
    · rename_i pc
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, door⟩, last⟩ := h
      have pc : m.node.reg.pc = 0xB78B := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at stop
        exact stop.resolve_right fun e => pc (beq_iff_eq.2 e)
      refine (taking codeY offY g pc door (K.decimal dec)).bind ?_
      rintro u ⟨codeU, offU, fu, L, decU, one⟩
      refine (Reach.halt (J := Spared u.p.ram) last (fun m h => ?_) (holding_spares u.p.ram) codeU offU fu fun _ _ => rfl).bind ?_
      · simp only [back, Bool.and_eq_true] at h; exact h.1.2
      rintro v ⟨codeV, _, M, m, h, i, stop⟩
      simp only [Bool.and_eq_true] at h
      refine Reach.here i.bad (i.quiet (by have := h.1; simp only [back, Bool.and_eq_true] at this; exact this.2))
        (ends_at codeV i (List.mem_singleton.1 stop) h.1 (.inr ⟨⟨fun a ha n1 n2 n3 => ?_, M.decimal decU, ?_⟩, i.byte h.2⟩))
      · have s := List.all_eq_true.1 spared_takes a ha
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, n1, n2, n3, or_false] at s
        exact (M a ha).trans ((L a s).trans (K a ha))
      · rw [M.count, ← one, K.count]
  · refine Reach.here b.here.bad ?_ ⟨b.here.code, steady, spares, 60000, _, _, Spared c.p.ram, ok, fun m h => ?_, holding_spares _, start, self, fun m r h f J => ?_⟩
    · rw [b.ram]; exact fit.quiet still
    · simp only [Bool.and_eq_true] at h; exact h.1
    · simp only [Bool.and_eq_true] at h; exact .inl ⟨J, waits_mem h.2 f⟩

theorem base_length : RoomLoad.base.length = 184 := by native_decide

theorem base_keeps : ∀ r ∈ RoomLoad.base, rowKeeps r.2 = true := by
  have part : ∀ i < 8, keepsPart RoomLoad.base i = true := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RoomLoad.kept0
    · exact RoomLoad.kept1
    · exact RoomLoad.kept2
    · exact RoomLoad.kept3
    · exact RoomLoad.kept4
    · exact RoomLoad.kept5
    · exact RoomLoad.kept6
    · exact RoomLoad.kept7
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [base_length] at hi
  refine List.all_eq_true.1 (part (i / 23) (by omega)) _ (List.mem_iff_getElem.2 ⟨i % 23, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop, base_length]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1; omega

theorem base_sizes : ([0, 1] : List UInt8).all (fun v => ([0, 1, 2] : List UInt8).all fun w => RoomLoad.base.all fun r =>
    (sized v w r.2).sub r.2) = true := by native_decide

theorem sized_base {v w : UInt8} (hv : v < 2) (hw : w < 3) {b : Ranked} (hb : b ∈ RoomLoad.base) {p : Plain} (h : Fits (sized v w b.2) p) :
    Fits b.2 p := by
  have a : v ∈ ([0, 1] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hv; bv_decide
  have b' : w ∈ ([0, 1, 2] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hw; bv_decide
  exact h.mono (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 base_sizes v a) w b') b hb)

/-- **What a handler run from a mask of the load leaves alone.** -/
theorem fall_keeps {v w : UInt8} (hv : v < 2) (hw : w < 3) {j : Nat} {c : Plan.Core} (h : On (fallRows v w) j c)
    (z : ∀ a ∈ span 0x7A2 5, c.p.ram a = 0) (dec : Decimal c.p.ram) {k : Nat} {d : Plan.Core} (t : Tick pipeSpec c k d) :
    Fell c.p.ram d.p.ram := by
  obtain ⟨code, al, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  exact row_keeps (base_keeps b hb) code al (sized_base hv hw hb fit) z dec t

theorem on_waits {v w : UInt8} (hv : v < 2) (hw : w < 3) {j : Nat} {c : Plan.Core} (h : On (fallRows v w) j c) :
    c.p.ram 0x0E = 0 ∨ c.p.ram 0x0E = 7 := by
  obtain ⟨_, _, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  have k := base_keeps b hb
  simp only [rowKeeps, Bool.and_eq_true] at k
  exact waits_mem k.1.2 (sized_base hv hw hb fit)

#print axioms fall_keeps
end Smb.Bound.Sweep

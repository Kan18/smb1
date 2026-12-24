import Smb.Level.Surface.HitTurn
import Smb.Level.Surface.HitPowerA
import Smb.Level.Surface.HitPowerB

/-! # The sixth turn with a power-up, under control -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem item_of {v : UInt8} (hv : v ∈ ([0x2E, 0x30, 0x31] : List UInt8)) {r : Ram} (h : Has (itemC v) r) : Has itemK r := fun d hd => by
  rw [List.mem_singleton.1 hd]
  have : r 0x1B = v := by simpa [VS.mem] using h (0x1B, .set [v]) (by simp [itemC])
  show (VS.set [0x2E, 0x30, 0x31]).mem (r 0x1B) = true
  rw [this]; simpa [VS.mem] using hv

/-- The turn is over. -/
structure Powered (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [(5 : Foe).x]) c
  tl : Has (turnC 5) c.p.ram
  slot : Has (offC 5) c.p.ram ∨ Has itemK c.p.ram
  kept : ∀ a ∈ sixKept, c.p.ram a = r a
  fate : Out c.p.ram ∨ ∀ a ∈ his, c.p.ram a = r a

theorem ends_have {y : Box} (hy : y ∈ sixEnds) {c : Plan.Core} (f : late.Fit y c) :
    Here 0xAF08 0xF9 (.set [(5 : Foe).x]) c ∧ Has (turnC 5) c.p.ram ∧ (Has (offC 5) c.p.ram ∨ Has itemK c.p.ram) := by
  simp only [sixEnds, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · obtain ⟨h1, h2⟩ := Here.of_fit f
    have h2 : Has (offC 5 ++ turnC 5) c.p.ram := h2.unsort (by native_decide)
    exact ⟨h1, h2.right, .inl h2.left⟩
  · obtain ⟨h1, h2⟩ := Here.of_fit f
    have h2 : Has (power ++ turnC 5) c.p.ram := h2.unsort (by native_decide)
    exact ⟨h1, h2.right, .inr (item_of (by decide) h2.left)⟩

/-- A way to the end of the turn on which nothing happens to him. -/
theorem quiet_end {pc : UInt16} {l : Cells} {hints : String} (hp : late.tripOk hints (some (0xAF08, sixEnds)) none sixAll [] [powerBox pc l] [] = true) {c : Plan.Core}
    (h : Here pc 0xF7 (.set [(5 : Foe).x]) c) (t : Has (missTail 5) c.p.ram) (k : Has l c.p.ram) : Thru late.spec V c (Powered c.p.ram) := by
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.fit ((t.left.app k).app t.right).sort) trivial).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    obtain ⟨h1, h2, h3⟩ := ends_have hy f
    exact ⟨h1, h2, h3, fun a ha => t.2.1 a (List.mem_append_right _ ha), .inr fun a ha => t.2.1 a (List.mem_append_left _ ha)⟩

theorem Powered.since {r r1 : Ram} {c : Plan.Core} (P : Powered r1 c) (e : ∀ a ∈ his ++ sixKept, r1 a = r a) : Powered r c :=
  ⟨P.here, P.tl, P.slot, fun a ha => (P.kept a ha).trans (e a (List.mem_append_right _ ha)), P.fate.imp_right fun f a ha => (f a ha).trans (e a (List.mem_append_left _ ha))⟩

theorem byte5 (u : UInt8) : u = 0 ∨ (upto 1 127).mem u = true ∨ (upto 128 128).mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => u == 0 || ((upto 1 127).mem u || (upto 128 128).mem u)) = true) u (mem_every u)
  simpa only [Bool.or_eq_true, beq_iff_eq] using this
theorem byte6 (u : UInt8) : (upto 0 6).mem u = true ∨ ∃ v ∈ [upto 6 122, upto 128 128], v.mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => (upto 0 6).mem u || [upto 6 122, upto 128 128].any fun v => v.mem u) = true) u (mem_every u)
  simpa only [Bool.or_eq_true, List.any_eq_true] using this

theorem Powered.along {r r1 : Ram} {c : Plan.Core} (P : Powered r1 c) (e : ∀ a ∈ his ++ (turnStack ++ sixKept), r1 a = r a) : Powered r c :=
  P.since fun a ha => e a (mem_of (by native_decide) ha)
theorem one_has {a : UInt16} {v : VS} {r : Ram} (e : v.mem (r a) = true) : Has [(a, v)] r := fun d hd => by rw [List.mem_singleton.1 hd]; exact e

/-- From `$BCD8` on. -/
theorem power_drawn {c2 : Plan.Core} (h2 : Here 0xBCD8 0xF7 (.set [(5 : Foe).x]) c2) (m2 : Has (missTail 5) c2.p.ram) (p2 : Has power c2.p.ram) (z : c2.p.ram 0x0E = 8) :
    Thru late.spec V c2 (Powered c2.p.ram) := by
  obtain ⟨b, hb⟩ := highs_all (c2.p.ram (Foe.high 5))
  refine (miss_step (List.all_eq_true.1 power_draws b (three b)) (by native_decide) h2 m2 (p2.app (one_has hb))).bind ?_
  rintro c3 ⟨h3, m3, ⟨l3, hl3, p3⟩, e3⟩
  refine Thru.mono (Q := Powered c3.p.ram) ?_ fun c' P => P.along e3
  have z3 : c3.p.ram 0x0E = 8 := (e3 _ (by native_decide)).trans z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl3
  rcases hl3 with rfl | rfl
  · exact quiet_end power_gone h3 m3 p3
  refine (Area.trip late_limits (Area.routine late_loader) takes _ _ _ _ power_met (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h3.fit ((m3.left.app ((ctrl_has z3).app p3)).app m3.right).sort) (Needs2.trivial (fun j hj r => by
      simp only [takes, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, takes])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    obtain ⟨g1, g2, g3⟩ := ends_have hy f
    have t : Trip false true sixBefore [(.opt, Did outFam5, away sixKept), (.opt, Did outFam5, away sixKept)] c3.p.ram c'.p.ram := t
    have t : Trip false true sixBefore (List.replicate 2 (.opt, Did outFam, away sixKept)) c3.p.ram c'.p.ram := by
      have w {m : Follow} {es es'} {r r' : Ram} (H : ∀ m r, Trip false true m es r r' → Trip false true m es' r r')
          (t : Trip false true m ((.opt, Did outFam5, away sixKept) :: es) r r') : Trip false true m ((.opt, Did outFam, away sixKept) :: es') r r' := by
        rcases t with ⟨e, t⟩ | ⟨e, _⟩ | ⟨a, b, s, d, t⟩
        · exact .inl ⟨e, H _ _ t⟩
        · cases e
        · exact .inr (.inr ⟨a, b, s, out5_did d, H _ _ t⟩)
      exact w (fun _ _ t => w (es' := []) (fun _ _ t => t) t) t
    rcases leave_trip (B := sixKept) (by native_decide) 2 (fun a ha => List.mem_append_right _ ha) t with s | ⟨o, s⟩
    · refine ⟨g1, g2, g3, fun a ha => s.1 a (List.mem_append_right _ ha), ?_⟩
      rcases s.2 (0x0E, outV) (List.mem_singleton.2 rfl) with e | e
      · refine .inr fun a ha => ?_
        by_cases z : a = 0x0E
        · subst z; exact e
        · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
      · exact .inl e
    · exact ⟨g1, g2, g3, s, .inl o⟩

/-- **A power-up's turn under control**: he takes it, or nothing happens to him. -/
theorem power_by {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [(5 : Foe).x]) c) (t : Has (turnC 5) c.p.ram) (k : Has (itemC 0x2E) c.p.ram) (z : c.p.ram 0x0E = 8) :
    Thru late.spec V c (Powered c.p.ram) := by
  refine (way (l := power ++ turnC 5) (l' := (backC ++ power) ++ turnC 5) power_in h (k.app t)).bind fun c1 ⟨h1, t1, e1, _⟩ => ?_
  have t1 : Has ((backC ++ power) ++ turnC 5) c1.p.ram := t1.unsort (by native_decide)
  have m1 : Has (missTail 5) c1.p.ram := t1.left.left.app t1.right
  refine Thru.mono (Q := Powered c1.p.ram) ?_ fun c' P => P.since e1
  have z1 : c1.p.ram 0x0E = 8 := (e1 _ (by native_decide)).trans z
  have step {pc e : UInt16} {v : VS} (hp : movesOk pc e v = true) {c : Plan.Core} (h : Here pc 0xF7 (.set [(5 : Foe).x]) c) (m : Has (missTail 5) c.p.ram)
      (p : Has power c.p.ram) (s : v.mem (c.p.ram 0x23) = true) : Thru late.spec V c fun c' => Here e 0xF7 (.set [(5 : Foe).x]) c' ∧ Has (missTail 5) c'.p.ram ∧
        Has power c'.p.ram ∧ ∀ a ∈ his ++ (turnStack ++ sixKept), c'.p.ram a = c.p.ram a :=
    (miss_step hp (by native_decide) h m (p.app (one_has s))).mono fun c' ⟨h, m, ⟨l, hl, p⟩, e⟩ => ⟨h, m, by rw [List.mem_singleton.1 hl] at p; exact p, e⟩
  rcases byte5 (c1.p.ram 0x23) with s | s | s
  · exact quiet_end power_rests h1 m1 (t1.left.right.app (one_has (by simp [VS.mem, s])))
  · refine (step power_grows h1 m1 t1.left.right s).bind fun c2 ⟨h2, m2, p2, e2⟩ => ?_
    refine Thru.mono (Q := Powered c2.p.ram) ?_ fun c' P => P.along e2
    rcases byte6 (c2.p.ram 0x23) with s | ⟨v, hv, s⟩
    · exact quiet_end power_low h2 m2 (p2.app (one_has s))
    · exact (step (List.all_eq_true.1 power_high v hv) h2 m2 p2 s).bind fun c3 ⟨h3, m3, p3, e3⟩ =>
        (power_drawn h3 m3 p3 (((e3 _ (by native_decide)).trans (e2 _ (by native_decide))).trans z1)).mono fun c' P => P.along e3
  · exact (step power_moves h1 m1 t1.left.right s).bind fun c2 ⟨h2, m2, p2, e2⟩ =>
      (power_drawn h2 m2 p2 ((e2 _ (by native_decide)).trans z1)).mono fun c' P => P.along e2

#print axioms power_by
end Smb.Level.Surface.Hits

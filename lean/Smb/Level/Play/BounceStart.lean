import Smb.Level.Play.Start

/-!
# The first picture buffer at the start of a frame

`Area.start_empty` is `Area.start` with one more fact: unless `$773` was 6, the interrupt has sent the first buffer and emptied it (`$300` = `$301` = 0). Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- **The start of a frame**, and what the interrupt emptied. -/
theorem Area.start_empty {A : Area} {w : List UInt16} (hs : A.startOk w = true) {c : Plan.Core} (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : A.Mem c.p.ram) :
    Thru A.spec [] c fun c' => A.Ready w c.p.ram c' ∧ (c.p.ram 0x773 ≠ 6 → c'.p.ram 0x300 = 0 ∧ c'.p.ram 0x301 = 0) := by
  simp only [Area.startOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨hfit, hw⟩, p1⟩, p2⟩, p3⟩ := hs
  have f := fits hfit
  have box {c : Plan.Core} {pc : UInt16} {v : UInt8} (h : At pc 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
      (m : A.Mem c.p.ram) (hv : c.p.ram 0x773 = v) : Holds (fun _ => true) A.G c.p.ram (selBox pc v) c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, fun d hd => by
      rw [List.mem_singleton.1 hd]; simp [VS.mem, hv], m.glob, fun _ _ => rfl⟩
  have first : Thru A.spec [] c (A.Here 0x80C3 (ptrOk A.G) ([0x340, 0x773] ++ (saved ++ w)) (List.range A.rels.size) c.p.ram) := by
    rcases f.sel _ (m.glob 0x773) with v | v
    · exact Thru.drop (A.piece p1 h m (List.mem_cons_self) (box h hf m v))
    · exact Thru.drop (A.piece p1 h m (List.mem_cons_of_mem _ List.mem_cons_self) (box h hf m v))
  have hsame0 : ∀ a ∈ [0x340, 0x773] ++ (saved ++ w), a < 0x800 ∧ a ∉ upCells := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (by decide : ∀ a ∈ ([0x340, 0x773] : List UInt16), a < 0x800 ∧ a ∉ upCells) a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (by decide : ∀ a ∈ saved, a < 0x800 ∧ a ∉ upCells) a ha
    · have := List.all_eq_true.1 hw a ha
      simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using this
  refine first.bind fun c1 H1 => (A.upload f (Area.pieceOk_limits p1) hsame0 H1).bind fun c2 ⟨hat, hfl, m2, e773, hsame⟩ => ?_
  have s773 : c2.p.ram 0x773 = c.p.ram 0x773 := hsame _ (List.mem_append_left _ (by decide))
  have s340 : c2.p.ram 0x340 = c.p.ram 0x340 := hsame _ (List.mem_append_left _ (by decide))
  obtain ⟨nb, hnb, hb⟩ := f.buf
  have com := (m2.rel nb hnb).2 hb
  have emptied {a b : UInt16} {c3 : Plan.Core} {post : Box → Bool} (hab : (a = 0x300 ∧ b = 0x301) ∨ (a = 0x340 ∧ b = 0x341))
      (H : A.Here 0x80E4 post (without a b ++ (saved ++ w)) A.plain c2.p.ram c3) (h0 : c3.p.ram a = 0) (h1 : c3.p.ram b = 0)
      (he : c3.p.ram 0x340 = 0) (h7 : c3.p.ram 0x773 = 0) : A.Ready w c.p.ram c3 := by
    have hc := cleared hab com h0 h1 fun d hd => H.same d (List.mem_append_left _ hd)
    refine ⟨H.here, H.flags, he, h7, ⟨H.base, H.glob, fun n hn => ?_⟩, fun d hd =>
      (H.same d (List.mem_append_right _ hd)).trans (hsame d (List.mem_append_right _ hd))⟩
    by_cases hbn : A.rels[n]!.buf = true
    · exact relOk_buffers (m2.rel n hn) (f.tops n hn hbn) hc
    · exact H.rel n (List.mem_filter.2 ⟨List.mem_range.2 hn, by simpa using hbn⟩)
  rcases f.sel _ (m2.glob 0x773) with v | v
  · refine (Thru.drop (A.piece p2 hat m2 (List.mem_singleton.2 rfl) (box hat hfl m2 v))).mono fun c3 H => ?_
    obtain ⟨b, hp, hk⟩ := H.box
    simp only [Bool.and_eq_true] at hp
    refine ⟨emptied (Or.inl ⟨rfl, rfl⟩) H (is_sound hp.1.1 hk) (is_sound hp.1.2 hk) ?_ (is_sound hp.2 hk), fun _ => ⟨is_sound hp.1.1 hk, is_sound hp.1.2 hk⟩⟩
    rw [H.same _ (List.mem_append_left _ (by decide)), s340]
    exact h2.resolve_right fun h => by rw [← s773, v] at h; cases h
  · refine (Thru.drop (A.piece p3 hat m2 (List.mem_singleton.2 rfl) (box hat hfl m2 v))).mono fun c3 H => ?_
    obtain ⟨b, hp, hk⟩ := H.box
    simp only [Bool.and_eq_true] at hp
    exact ⟨emptied (Or.inr ⟨rfl, rfl⟩) H (is_sound hp.1.1 hk) (is_sound hp.1.2 hk) (is_sound hp.1.1 hk) (is_sound hp.2 hk), fun n => absurd (s773 ▸ v) n⟩

#print axioms Area.start_empty
end Smb.Level.Play

import Smb.Level.Play.Handler

/-!
# From one area's condition to another's

Two descriptions of the same level, such as one that stops before an object the loader has not reached and one that
has it: when every cell's set of the first is inside the second's, and every relation of the second is a wider copy
of one of the first, play that meets the first meets the second (`Area.Mem.widen`). The check is `Area.widensTo`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum

/-- The relation `t` has the cells of `s`, and each row of `s` is inside one of `t`'s. -/
def tieSub (s t : Tie) : Bool :=
  s.cs == t.cs && s.buf == t.buf &&
    s.vals.all fun sv => t.vals.any fun tv => sv.length == tv.length && (sv.zip tv).all fun p => p.1.sub p.2

def Area.widensTo (A B : Area) : Bool :=
  A.world == B.world && A.level == B.level && decide (B.G.size ≤ 0x800) &&
    (List.range 0x800).all (fun n => (gAt A.G n.toUInt16).sub (gAt B.G n.toUInt16)) &&
    (List.range B.rels.size).all fun n => (List.range A.rels.size).any fun m => tieSub A.rels[m]! B.rels[n]!

theorem zip_widen {ram : Ram} : ∀ (cs : List UInt16) (sv tv : List VS), sv.length = tv.length →
    (sv.zip tv).all (fun p => p.1.sub p.2) = true → (∀ c ∈ cs.zip sv, c.2.mem (ram c.1) = true) →
    ∀ c ∈ cs.zip tv, c.2.mem (ram c.1) = true
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], tv, hl, _, _ => by
      cases tv with
      | nil => simp
      | cons _ _ => simp at hl
  | a :: cs, s :: sv, tv, hl, hs, hm => by
      cases tv with
      | nil => simp at hl
      | cons t tv =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons, Nat.add_right_cancel_iff,
          List.mem_cons, forall_eq_or_imp] at hl hs hm ⊢
        exact ⟨VS.sub_sound hs.1 hm.1, zip_widen cs sv tv hl hs.2 hm.2⟩

theorem relOk_widen {s t : Tie} {ram : Ram} (h : tieSub s t = true) (hr : RelOk s ram) : RelOk t ram := by
  simp only [tieSub, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hc, hb⟩, hv⟩ := h
  obtain ⟨⟨row, hm, hrow⟩, hbuf⟩ := hr
  have ce : s.cells = t.cells := by unfold Tie.cells; rw [hc, hb]
  refine ⟨?_, fun k => hbuf (hb ▸ k)⟩
  obtain ⟨sv, hsv, rfl⟩ := List.mem_map.1 hm
  obtain ⟨tv, htv, hl, hs⟩ := hv sv hsv
  refine ⟨t.cells.zip tv, List.mem_map.2 ⟨tv, htv, rfl⟩, ?_⟩
  rw [← ce]
  exact zip_widen _ sv tv (by simpa using hl) (List.all_eq_true.2 hs) hrow

theorem Area.Mem.widen {A B : Area} {r : Ram} (h : A.widensTo B = true) (m : A.Mem r) : B.Mem r := by
  simp only [Area.widensTo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hw, hl⟩, hs⟩, hg⟩, hr⟩ := h
  refine ⟨?_, fun a => ?_, fun n hn => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := m.base
    exact ⟨b1, b2, hw ▸ b3, hl ▸ b4⟩
  · by_cases ha : a < 0x800
    · have := hg a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
      exact VS.sub_sound this (m.glob a)
    · rw [gAt_out hs ha]; exact isTop_mem rfl _
  · obtain ⟨k, hk, ht⟩ := hr n hn
    exact relOk_widen ht (m.rel k hk)

theorem Area.Between.widen {A B : Area} {r : Ram} (h : A.widensTo B = true) (b : A.Between r) : B.Between r :=
  ⟨b.mem.widen h, b.two, b.decimal⟩

theorem _root_.Smb.Level.Entry.widen {A B : Area} {c : Plan.Core} (h : A.widensTo B = true) (e : Entry A.Between c) : Entry B.Between c :=
  { e with ram := e.ram.widen h }

/-- Two areas of one level with one event have one goal. -/
theorem Area.spec_eq {A B : Area} (hw : A.world = B.world) (hl : A.level = B.level) (he : A.ev = B.ev) : A.spec = B.spec := by
  unfold Area.spec
  congr 1
  funext r
  simp only [Area.evOut, hw, hl, he]

end Smb.Level.Play

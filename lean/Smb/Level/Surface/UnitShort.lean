import Smb.Level.Surface.UnitTrailFrame
import Smb.Level.Surface.UnitShortA
import Smb.Level.Surface.UnitShortB
import Smb.Level.Surface.UnitShortC
import Smb.Level.Surface.UnitShortD
import Smb.Level.Surface.UnitShortE

/-!
# Short of the pole he does not take hold of it

`short_free`: from `$B15A` at pixel 2672 to 3135 the first visit of `$B15D` finds `$0E` at 8 or 3, whatever the blocks are and at any height.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Pixel 2672 to 3135. -/
def Short (q : Ram) : Prop := 684032 ≤ placeR q ∧ placeR q < 802816

private theorem spanX_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (spanX a n).mem u = true := by
  simp only [spanX, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

theorem Short.cells {q : Ram} (h : Short q) : (q 0x6D = 0x0A ∧ (spanX 0x70 0x90).mem (q 0x86) = true) ∨ (q 0x6D = 0x0B ∧ (spanX 0 0x70).mem (q 0x86) = true) ∨
    (q 0x6D = 0x0B ∧ (spanX 0x70 0x70).mem (q 0x86) = true) ∨ (q 0x6D = 0x0B ∧ (spanX 0xE0 0x20).mem (q 0x86) = true) ∨ (q 0x6D = 0x0C ∧ (spanX 0 0x40).mem (q 0x86) = true) := by
  obtain ⟨a, b⟩ := h
  unfold placeR at a b
  have h1 := (q 0x6D).toNat_lt; have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
  have pg : (q 0x6D).toNat = 10 ∨ (q 0x6D).toNat = 11 ∨ (q 0x6D).toNat = 12 := by omega
  rcases pg with k | k | k
  · exact .inl ⟨UInt8.toNat_inj.1 (show (q 0x6D).toNat = 10 by omega), spanX_mem (by omega) (by omega)⟩
  · have e : q 0x6D = 0x0B := UInt8.toNat_inj.1 (show (q 0x6D).toNat = 11 by omega)
    rcases Nat.lt_or_ge (q 0x86).toNat 0x70 with l | l
    · exact .inr (.inl ⟨e, spanX_mem (by omega) (by omega)⟩)
    rcases Nat.lt_or_ge (q 0x86).toNat 0xE0 with l' | l'
    · exact .inr (.inr (.inl ⟨e, spanX_mem (by omega) (by omega)⟩))
    · exact .inr (.inr (.inr (.inl ⟨e, spanX_mem (by omega) (by omega)⟩)))
  · exact .inr <| .inr <| .inr <| .inr ⟨UInt8.toNat_inj.1 (show (q 0x6D).toNat = 12 by omega), spanX_mem (by omega) (by omega)⟩

/-- Behind the collision, short of the pole. -/
structure Missed (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xB15D 0xF7 .top c
  does : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 3
  same : ∀ a, a < 0x800 → inRanges shortW a = false → c.p.ram a = r a

attribute [local irreducible] late shortW shortR in
set_option maxRecDepth 100000 in
/-- **Short of the pole he does not take hold of it.** -/
theorem short_free {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (s : Has stSteer c.p.ram)
    (state : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (p : Short c.p.ram) : Thru late.spec (0xB15D :: V) c (Missed c.p.ram) := by
  have pre {pg : UInt8} {x : VS} (e : c.p.ram 0x6D = pg) (m : x.mem (c.p.ram 0x86) = true) : Has (shortPre pg x) c.p.ram := by
    refine Has.sort fun d hd => ?_
    simp only [bodyC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s _ (by simp [stSteer])
    · exact s _ (by simp [stSteer])
    · exact s _ (by simp [stSteer])
    · rcases state with e | e | e <;> simp [VS.mem, e]
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC])
    · exact k _ (by simp [stackC])
    · exact k _ (by simp [stackC])
    · simp [VS.mem, e]
    · exact m
  have go {pg : UInt8} {x : VS} (ok : late.familiesOk shortR .top 0xB15A 0xB15D 0xF7 (shortFam pg x) = true) (e : c.p.ram 0x6D = pg) (m : x.mem (c.p.ram 0x86) = true) :
      Thru late.spec (0xB15D :: V) c (Missed c.p.ram) := by
    refine (did_at ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h.here h.flags rfl (pre e m) h.mem).mono ?_
    rintro c' ⟨a, _, l, hl, post⟩
    obtain rfl : l = [(0x0E, .set [3, 8])] := List.mem_singleton.1 hl
    have w := post (0x0E, .set [3, 8]) (List.mem_singleton.2 rfl)
    have w : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 8 := by simpa [VS.mem] using w
    exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, w.symm, a.same⟩
  rcases p.cells with ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact go shortC e m
  · exact go shortD e m
  · exact go shortE e m
  · exact go shortA e m
  · exact go shortB e m

#print axioms short_free
end Smb.Level.Surface.Steer

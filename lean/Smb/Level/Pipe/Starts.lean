import Smb.Level.Pipe.Through
import Smb.Bound.SweepPlay
import Smb.Bound.SweepReloadLeg

/-!
# Control at the start of 1-1 begins a stage of play

`Landing.stage`: the first control, from the menu. `Restart.stage`: control after a death. Both are the start of the 366 frames
in `Pace366`.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned Landing Restart withCoins)
open Smb.Bound.Opening33 (X readX)

/-- The cells that hold no pipe top and no sideways pipe end. -/
def bare (i : UInt16) : Bool := (0x500 ≤ i && i ≤ 0x69F) || i == 0x3E8 || i == 0x3E9

/-- Cells in which `blank` knows more than `early`, and what they hold at control. -/
def fixed : List (UInt16 × UInt8) := [(0x0E, 8), (0x752, 0), (0x762, 0), (0x767, 0), (0x757, 0), (0x1FD, 0xA5), (0x75B, 0)]

/-- `early`'s condition, without pipe tops and with the cells `fixed`, is `blank`'s. -/
def blankFrom : Bool :=
  early.world == blank.world && early.level == blank.level && decide (blank.G.size ≤ 0x800) &&
    (List.range 0x800).all (fun n =>
      let i := n.toUInt16
      if bare i then (List.range 256).all fun v =>
        v == 0x10 || v == 0x11 || v == 0x1F || !(gAt early.G i).mem v.toUInt8 || (gAt blank.G i).mem v.toUInt8
      else match fixed.lookup i with
        | some v => (gAt blank.G i).mem v
        | none => (gAt early.G i).sub (gAt blank.G i)) &&
    (List.range blank.rels.size).all fun n => (List.range early.rels.size).any fun m => tieSub early.rels[m]! blank.rels[n]!

theorem blank_from : blankFrom = true := by native_decide

theorem lookup_mem : ∀ {l : List (UInt16 × UInt8)} {i : UInt16} {v : UInt8}, l.lookup i = some v → (i, v) ∈ l
  | [], _, _, h => by cases h
  | (j, w) :: l, i, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem blank_mem {r : Ram} (m : early.Mem r) (t : ∀ i, bare i = true → r i ≠ 0x10 ∧ r i ≠ 0x11 ∧ r i ≠ 0x1F)
    (f : ∀ d ∈ fixed, r d.1 = d.2) : blank.Mem r := by
  have h := blank_from
  simp only [blankFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hw, hl⟩, hs⟩, hg⟩, hr⟩ := h
  refine ⟨?_, fun a => ?_, fun n hn => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := m.base
    exact ⟨b1, b2, hw ▸ b3, hl ▸ b4⟩
  · by_cases ha : a < 0x800
    · have k := hg a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      simp only [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
      have g := m.glob a
      by_cases hb : bare a = true
      · rw [ite_eq_left hb] at k
        obtain ⟨n0, n1, n2⟩ := t a hb
        have k := List.all_eq_true.1 k (r a).toNat (List.mem_range.2 (r a).toNat_lt)
        have n0 : ¬ (r a).toNat = 0x10 := fun h => n0 (UInt8.toNat_inj.1 h)
        have n1 : ¬ (r a).toNat = 0x11 := fun h => n1 (UInt8.toNat_inj.1 h)
        have n2 : ¬ (r a).toNat = 0x1F := fun h => n2 (UInt8.toNat_inj.1 h)
        simpa [n0, n1, n2, show (r a).toNat.toUInt8 = r a from UInt8.ofNat_toNat, g] using k
      · rw [ite_eq_right hb] at k
        split at k
        · rename_i v e
          rw [f _ (lookup_mem e)]; exact k
        · exact VS.sub_sound k g
    · rw [gAt_out hs ha]; exact isTop_mem rfl _
  · obtain ⟨k, hk, ht⟩ := hr n hn
    exact relOk_widen ht (m.rel k hk)

theorem early_ends : early.listEnd = 0x62 := by native_decide

theorem blank_stale {r : Ram} (m : blank.Mem r) : Play.stale r := by
  have k : (gAt blank.G 0x6FF).sub (.set [0, 1, 2, 3, 0xFD, 0xFE, 0xFF]) = true := by native_decide
  have := VS.sub_sound k (m.glob 0x6FF)
  unfold Play.stale
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this
  rcases this with e | e | e | e | e | e | e <;> rw [e] <;> decide

/-- **From first control.** -/
theorem Landing.going {c : Plan.Core} (h : Landing c) : Going blank Pace366 0 0 c ∧ c.p.ram 0x0E = 8 := by
  have b := (Smb.Bound.Sweep.Landing.opening h).begins
  have L (i : UInt16) (v : UInt8) (hi : (i, v) ∈ Smb.Bound.Sweep.openingLayout) := h.layout.atByte i v hi
  have T (i : UInt16) (v : UInt8) (hi : (i, v) ∈ Smb.Bound.Sweep.terrainLayout) := h.terrain.atByte i v hi
  have P (i : UInt16) (v : UInt8) (hi : (i, v) ∈ Smb.Bound.Sweep.plainLayout) := h.plain.atByte i v hi
  have a5 : c.p.ram 0x1FD = 0xA5 := by
    obtain ⟨s, f, ok⟩ := h.checked
    simp only [Smb.Bound.Sweep.enters, Smb.Bound.Sweep.AreaDoor.check, Smb.Bound.Sweep.areaMask, Bool.and_eq_true] at ok
    exact (f.frameMask ok.2.1.1.1.1).saved
  have m : blank.Mem c.p.ram := blank_mem b.entry.ram.mem (fun i hi => by
      simp only [bare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
      rcases hi with (hi | rfl) | rfl
      · exact ⟨(h.caps.grid i hi.1 hi.2).1, (h.caps.grid i hi.1 hi.2).2, h.sides.grid i hi.1 hi.2⟩
      · exact ⟨h.caps.copy0.1, h.caps.copy0.2, h.sides.copy0⟩
      · exact ⟨h.caps.copy1.1, h.caps.copy1.2, h.sides.copy1⟩) (fun d hd => by
      simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact b.engine
      · exact P _ _ (by decide)
      · exact P _ _ (by decide)
      · exact P _ _ (by decide)
      · exact P _ _ (by decide)
      · exact a5
      · exact P _ _ (by decide))
  have sc : Scroll.screen c.p.ram = 0 := by
    unfold Scroll.screen; rw [L 0x71A 0 (by decide), L 0x71C 0 (by decide)]; decide
  have v0 : c.p.ram 0x57 = 0 := L _ _ (by decide)
  have stale := blank_stale m
  refine ⟨⟨{ b.entry with ram := ⟨m, b.entry.ram.two, b.entry.ram.decimal⟩ }, h.aligned, ?_, ⟨by rw [blank_end, ← early_ends]; exact b.load.1, ?_⟩, ?_,
    Nat.zero_le _, by omega⟩, b.engine⟩
  · refine .inr (.inr ⟨⟨b.steer.firm, stale⟩, .inr (.inr ⟨b.engine, fun v hv => ?_, P _ _ (by decide), b.steer.size, T _ _ (by decide)⟩)⟩)
    refine Pace366.start ?_ b.place
    have : v = 0 := by rcases hv with rfl | rfl; exact v0; rfl
    subst this
    simp only [readX, L 0x700 0 (by decide), L 0x703 0 (by decide), L 0x705 0 (by decide), L 0x33 1 (by decide), L 0x45 0 (by decide)]
  · exact Nat.le_trans b.load.2 (by decide)
  · unfold Lead; have := b.load.2; omega

/-- `$765`, the coins of the player who is not on, does not matter in `blank`. -/
def coinFree : Bool := isTop (gAt blank.G 0x765) && (List.range blank.rels.size).all fun n => !(blank.rels[n]!).cells.contains 0x765
theorem coin_free : coinFree = true := by native_decide

theorem blank_coins {r r' : Ram} (m : blank.Mem r) (e : ∀ a, a ≠ 0x765 → r' a = r a) : blank.Mem r' := by
  have h := coin_free
  simp only [coinFree, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨b1, b2, b3, b4⟩ := m.base
  refine ⟨⟨(e _ (by decide)).trans b1, (e _ (by decide)).trans b2, (e _ (by decide)).trans b3, (e _ (by decide)).trans b4⟩, fun a => ?_, fun n hn => ?_⟩
  · by_cases ha : a = 0x765
    · rw [ha]; exact isTop_mem h.1 _
    · rw [e a ha]; exact m.glob a
  · exact relOk_congr (fun a ha => e a fun h' => h.2 n hn (h' ▸ ha)) (m.rel n hn)

/-- **From control after a death.** -/
theorem Restart.going {c : Plan.Core} (h : Restart c) : Going blank Pace366 0 0 c ∧ c.p.ram 0x0E = 8 := by
  obtain ⟨g, e8⟩ := Landing.going h.but
  have e : ∀ a, a ≠ 0x765 → c.p.ram a = (withCoins 0 c).p.ram a := fun a ha => by simp [withCoins, ha]
  have es : ∀ a ∈ loading.held, c.p.ram a = (withCoins 0 c).p.ram a := fun a ha => e a (by revert a; decide)
  have dr : Drift (withCoins 0 c).p.ram c.p.ram := .of_same fun a ha => e a (by revert a; decide)
  have sc := screen_congr es
  have g6 := g.entry
  refine ⟨⟨⟨g6.pc, g6.sp, g6.bad, g6.i, g6.code, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, blank_coins g6.ram.mem e, ?_, ?_⟩, h.aligned, ?_,
    g.load.congr es, g.lead.congr es, Nat.zero_le _, by rw [sc]; exact g.high⟩, (e _ (by decide)).trans e8⟩
  · rw [e _ (by decide)]; exact g6.frame.saved.1
  · rw [e _ (by decide)]; exact g6.frame.saved.2.1
  · rw [e _ (by decide)]; exact g6.frame.saved.2.2
  · rw [e _ (by decide)]; exact g6.frame.ctrl
  · rw [e _ (by decide)]; exact g6.flags
  · rw [e 0x340 (by decide), e 0x773 (by decide)]; exact g6.ram.two
  · rw [e _ (by decide)]; exact g6.ram.decimal
  · exact g.phase.drift dr (fun a ha => e a (by revert a; decide)) (.inr (e _ (by decide))) (.inr (.inl (e _ (by decide)))) (.inl (e _ (by decide)))

/-- A start of play is a stage of it. -/
theorem Going.stage {F : Nat → X → Nat → Prop} {n : Nat} {c : Plan.Core} (h : Going blank F 0 n c ∧ c.p.ram 0x0E = 8) (hn : 3 * n ≤ 388) : Stage F n c :=
  ⟨by rw [h.2]; decide, .inl ⟨h.1, Nat.le_trans h.1.load.2 (by omega)⟩⟩

#print axioms Landing.going
#print axioms Restart.going
end Smb.Level.Pipe

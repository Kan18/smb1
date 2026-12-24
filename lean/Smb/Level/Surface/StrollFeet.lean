import Smb.Level.Surface.StrollClearHead
import Smb.Level.Surface.CastleStrideRun

/-!
# The collision on the clear way to the castle, as a joint

`feetJoint`, `$B15A` to `$B15D`: in the air nothing happens to him but `$1D` = 2, and at the floor he lands or stands. The floor (`floorAt`) is the block below the pole up to
pixel `$C6C`, and the ground behind it. Bit 0 of `$490` stays set, and `$0E` stays 5.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

variable {r r' : Ram}

def floorAt (r : Ram) : UInt8 := if r 0x86 < 0x6D then 0xA0 else 0xB0

/-- Behind his movement: where he is, and no deeper than 4 pixels in the floor. -/
structure OnFeet (r : Ram) : Prop where
  page : r 0x6D = 0x0C
  one : r 0xB5 = 1
  state : r 0x1D = 0 ∨ r 0x1D = 2
  fall : r 0x9F ≤ 4
  pace : r 0x57 ≤ 0x28
  spot : (r 0x86 ∈ onBlock ∧ r 0xCE ≤ 0xA4) ∨ (r 0x86 = 0x6D ∧ 1 ≤ r 0x57 ∧ r 0xCE ≤ 0xB4) ∨ (r 0x86 ∈ beyond ∧ r 0xCE ≤ 0xB4)
  map : Known clearMap r

/-- **What the collision does.** -/
structure FeetStep (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges footRanges a = false → r' a = r a
  engine : r' 0x0E = 5
  free : r' 0x490 &&& 1 = 1
  one : r' 0xB5 = 1
  lands : (r' 0x1D = 2 ∧ r' 0xCE = r 0xCE ∧ r' 0x9F = r 0x9F ∧ r' 0x433 = r 0x433 ∧ r 0xCE < floorAt r) ∨
    (r' 0x1D = 0 ∧ r' 0xCE = floorAt r ∧ r' 0x9F = 0 ∧ r' 0x433 = 0)

theorem odd_of {v : UInt8} (h : odds.mem v = true) : v &&& 1 = 1 := by
  have all : ∀ u ∈ (List.range 128).map (fun i => (2 * i + 1).toUInt8), u &&& 1 = 1 := by native_decide
  exact all _ (by simpa [odds, VS.mem] using h)

theorem last_size {r : Ram} (m : last.Mem r) : (VS.set [0, 1]).mem (r 0x754) = true ∧ (VS.set [0, 4]).mem (r 0x714) = true ∧ r 0x74E = 1 := by
  have g {a : UInt16} {v : VS} (h : (gAt last.G a).sub v = true) : v.mem (r a) = true := VS.sub_sound h (m.glob a)
  exact ⟨g (by native_decide), g (by native_decide), by simpa [VS.mem] using g (a := 0x74E) (v := .set [1]) (by native_decide)⟩

section
attribute [local irreducible] last clearMap

theorem feet_pre {px vs st ys : List UInt8} (h : OnFeet r) (m : last.Mem r) (auto : Known (autoCells 5 1) r) (h1 : r 0x86 ∈ px) (h2 : r 0x57 ∈ vs) (h3 : r 0x1D ∈ st) (h4 : r 0xCE ∈ ys) :
    ∀ d ∈ feetPre px vs st ys, d.2.mem (r d.1) = true := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, z3⟩ := last_size m
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [VS.mem] using h3
      · exact one_mem h.page
      · simpa [VS.mem] using h1
      · simpa [VS.mem] using h2
      · simpa [VS.mem] using h4
      · exact one_mem h.one
      · exact ups_fit (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 h.fall)
      · exact one_mem z3
      · exact z1
      · exact z2
      · exact one_mem g1
      · exact one_mem g2
      · exact one_mem g3
    · exact h.map d hd
  · exact auto d hd

end

section
attribute [local irreducible] last clearMap feetPre airCases groundCases ups

theorem feet_run {c : Plan.Core} (h : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (f : OnFeet c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 footRanges c.p.ram c' ∧ FeetStep c.p.ram c'.p.ram := by
  have st : c.p.ram 0x1D ∈ ([0, 2] : List UInt8) := by rcases f.state with e | e <;> rw [e] <;> decide
  have v0 : c.p.ram 0x57 ∈ anyPace := ups_mem (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 f.pace)
  have y (a b : Nat) (h1 : a ≤ (c.p.ram 0xCE).toNat) (h2 : (c.p.ram 0xCE).toNat ≤ b) : c.p.ram 0xCE ∈ ups a b := ups_mem h1 h2
  have air {px vs ys : List UInt8} (mem : (feetPre px vs [0, 2] ys, openAir) ∈ airCases) (h1 : c.p.ram 0x86 ∈ px) (h2 : c.p.ram 0x57 ∈ vs) (h4 : c.p.ram 0xCE ∈ ys)
      (low : c.p.ram 0xCE < floorAt c.p.ram) : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 footRanges c.p.ram c' ∧ FeetStep c.p.ram c'.p.ram := by
    refine (Area.cases air_table mem h fl (feet_pre f m auto h1 h2 st h4) m).mono fun c' ⟨a, p⟩ => ?_
    have s {i : UInt16} (l : i < 0x800) (n : inRanges stayRanges i = false) := a.same i l n
    refine ⟨⟨a.here, a.flags, a.mem, fun i l n => a.same i l (stay_wide n)⟩, fun i l n => a.same i l (stay_wide n), one_of p (by simp [openAir]), odd_of (p (0x490, odds) (by simp [openAir])),
      (s (by decide) (by decide)).trans f.one, .inl ⟨one_of p (by simp [openAir]), s (by decide) (by decide), s (by decide) (by decide), s (by decide) (by decide), low⟩⟩
  have ground {px vs ys : List UInt8} {q : UInt8} (mem : (feetPre px vs [0, 2] ys, stoodAt q) ∈ groundCases) (h1 : c.p.ram 0x86 ∈ px) (h2 : c.p.ram 0x57 ∈ vs) (h4 : c.p.ram 0xCE ∈ ys)
      (e : floorAt c.p.ram = q) : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 footRanges c.p.ram c' ∧ FeetStep c.p.ram c'.p.ram := by
    refine (Area.cases ground_table mem h fl (feet_pre f m auto h1 h2 st h4) m).mono fun c' ⟨a, p⟩ => ?_
    exact ⟨a, a.same, one_of p (by simp [stoodAt]), odd_of (p (0x490, odds) (by simp [stoodAt])), one_of p (by simp [stoodAt]),
      .inr ⟨one_of p (by simp [stoodAt]), by rw [e]; exact one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt])⟩⟩
  have k127 : (0x7F : Nat) = 127 := rfl
  rcases f.spot with ⟨p, low⟩ | ⟨p, v1, low⟩ | ⟨p, low⟩
  · have fa : floorAt c.p.ram = 0xA0 := by
      have : ∀ u ∈ onBlock, u < 0x6D := by unfold onBlock; decide
      exact ite_eq_left (this _ p)
    have low := UInt8.le_iff_toNat_le.1 low
    simp only [UInt8.reduceToNat] at low
    by_cases a : (c.p.ram 0xCE).toNat < 0xA0
    · have lt : c.p.ram 0xCE < floorAt c.p.ram := by rw [fa]; exact UInt8.lt_iff_toNat_lt.2 a
      by_cases b : (c.p.ram 0xCE).toNat < 0x80
      · exact air (by simp [airCases]) p v0 (y 0 0x7F (by omega) (by omega)) lt
      · exact air (by simp [airCases]) p v0 (y 0x80 0x9F (by omega) (by omega)) lt
    · exact ground (by simp [groundCases]) p v0 (y 0xA0 0xA4 (by omega) (by omega)) fa
  · have fa : floorAt c.p.ram = 0xB0 := by unfold floorAt; rw [p]; decide
    have v1 : c.p.ram 0x57 ∈ ups 1 0x28 := ups_mem (UInt8.le_iff_toNat_le.1 v1) (UInt8.le_iff_toNat_le.1 f.pace)
    have low := UInt8.le_iff_toNat_le.1 low
    simp only [UInt8.reduceToNat] at low
    by_cases a : (c.p.ram 0xCE).toNat < 0xB0
    · have lt : c.p.ram 0xCE < floorAt c.p.ram := by rw [fa]; exact UInt8.lt_iff_toNat_lt.2 a
      by_cases b : (c.p.ram 0xCE).toNat < 0x80
      · exact air (px := [0x6D]) (by simp [airCases]) (List.mem_singleton.2 p) v1 (y 0 0x7F (by omega) (by omega)) lt
      · exact air (px := [0x6D]) (by simp [airCases]) (List.mem_singleton.2 p) v1 (y 0x80 0xAF (by omega) (by omega)) lt
    · exact ground (px := [0x6D]) (by simp [groundCases]) (List.mem_singleton.2 p) v1 (y 0xB0 0xB4 (by omega) (by omega)) fa
  · have fa : floorAt c.p.ram = 0xB0 := by
      have : ∀ u ∈ beyond, ¬ u < 0x6D := by native_decide
      exact ite_eq_right (this _ p)
    have low := UInt8.le_iff_toNat_le.1 low
    simp only [UInt8.reduceToNat] at low
    by_cases a : (c.p.ram 0xCE).toNat < 0xB0
    · have lt : c.p.ram 0xCE < floorAt c.p.ram := by rw [fa]; exact UInt8.lt_iff_toNat_lt.2 a
      by_cases b : (c.p.ram 0xCE).toNat < 0x80
      · exact air (by simp [airCases]) p v0 (y 0 0x7F (by omega) (by omega)) lt
      · exact air (by simp [airCases]) p v0 (y 0x80 0xAF (by omega) (by omega)) lt
    · exact ground (by simp [groundCases]) p v0 (y 0xB0 0xB4 (by omega) (by omega)) fa

end

section
attribute [local irreducible] last clearMap

/-- **The collision on the clear way.** -/
def feetJoint : Joint last where
  cut := feetCut
  eff := FeetStep
  need := OnFeet
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [feetCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB15A 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (feet_run at_ fl f.mem auto n).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    simp only [feetNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem s.engine
    · have all : ∀ i : Fin 256, UInt8.ofNat i.val &&& 1 = 1 → odds.mem (UInt8.ofNat i.val) = true := by native_decide
      have o := all ⟨(c'.p.ram 0x490).toNat, (c'.p.ram 0x490).toNat_lt⟩
      simp only [UInt8.ofNat_toNat] at o
      exact o s.free
    · rcases s.lands with ⟨e, _⟩ | ⟨e, _⟩ <;> (show (VS.set [0, 2]).mem (c'.p.ram 0x1D) = true; rw [e]; decide)
    · exact one_mem s.one
end

#print axioms feetJoint
end Smb.Level.Surface.Home

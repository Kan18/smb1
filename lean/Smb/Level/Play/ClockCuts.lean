import Smb.Level.Play.Digits

/-!
# The other cuts of a frame in which the game timer is followed

`timersJoint`: the loop `$8100` to `$8119` that lowers the timers, `$787` among them by at most 1. `resetJoint`: `$B786` to
`$B78B`, where `RunGameTimer` sets `$787` to `$18`, with `$787` at 0 before. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- `$787` as it is, or one lower. -/
def lowered (u : UInt8) : List UInt8 := if u = 0 then [0] else [u, u - 1]

def timerCases : List (Cells × Cells) := allBytes.map fun u => ([(0x787, .set [u])], [(0x787, .set (lowered u))])
def clockRanges : List (UInt16 × UInt16) := [(0x77F, 0x7A3)]

/-- The timers go down. -/
structure Lowered (r r' : Ram) : Prop where
  clock : r' 0x787 = r 0x787 ∨ r 0x787 ≠ 0 ∧ r' 0x787 = r 0x787 - 1
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

def timersCut : Cut where
  pc := 0x8100
  pre b := b.s == 0xFC && b.p.sub (.set flags) && low b
  after b := [pastBox b 0x8119 clockRanges []]

theorem mem_allBytes (u : UInt8) : u ∈ allBytes := by
  simp only [allBytes, List.mem_map, List.mem_range]
  exact ⟨u.toNat, u.toNat_lt, UInt8.ofNat_toNat⟩

def timersJoint (A : Area) {hints : String} (hp : A.casesOk hints 0x8100 0x8119 0xFC clockRanges timerCases = true) : Joint A where
  cut := timersCut
  eff := Lowered
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    refine (Area.cases hp (List.mem_map.2 ⟨c.p.ram 0x787, mem_allBytes _, rfl⟩)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem).mono ?_
    rintro c' ⟨q, post⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨?_, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    have := post _ (List.mem_singleton.2 rfl)
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, lowered] at this
    split at this
    · rename_i e; exact .inl (by rw [e]; simpa using this)
    · rename_i e; exact (by simpa using this : _ ∨ _).imp id fun h => ⟨e, h⟩

/-- `$787` is set from 0 to `$18`. -/
def Reset (r r' : Ram) : Prop := r 0x787 = 0 ∧ r' 0x787 = 0x18 ∧ ∀ a, a < 0x800 → a ≠ 0x787 → r' a = r a

theorem only_787 {a : UInt16} (hn : a ≠ 0x787) : inRanges [(0x787, 0x787)] a = false := by
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false]
  bv_decide

def resetCases : List (Cells × Cells) := [([(0x787, .set [0])], [(0x787, .set [0x18])])]

def resetCut (g : Global) (s : UInt8) : Cut where
  pc := 0xB786
  pre b := b.s == s && b.p.sub (.set flags) && low b && (known g b 0x787).sub (.set [0])
  after b := [pastBox b 0xB78B [(0x787, 0x787)] [(0x787, .set [0x18])]]

def resetJoint (A : Area) {hints : String} {s : UInt8} (hp : A.casesOk hints 0xB786 0xB78B s [(0x787, 0x787)] resetCases = true) : Joint A where
  cut := resetCut A.G s
  eff := Reset
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [resetCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have k := VS.sub_sound h4 (known_mem hh 0x787)
    refine (Area.cases hp (List.mem_singleton.2 rfl)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (fun d hd => by rw [List.mem_singleton.1 hd]; exact k) f.mem).mono ?_
    rintro c' ⟨q, post⟩
    have same (a : UInt16) (ha : a < 0x800) (hn : a ≠ 0x787) : c'.p.ram a = c.p.ram a := q.same a ha (only_787 hn)
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => post d hd⟩,
      ⟨by simpa [VS.mem] using k, by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl), same⟩,
      fun a ha => same a (by revert a; decide) (by revert a; decide)⟩

/-- The cases at the test of `$787`, and at the test for three zeros. -/
def clockAlts : List Cells := [[(0x787, .set [0])], [(0x787, .set (allBytes.filter (· != 0)))]]
def nine : VS := .set ((List.range 9).map fun n => (n + 1).toUInt8)
def digitAlts : List Cells := [digitSets nine tenSet tenSet, digitSets (.set [0]) nine tenSet, digitSets (.set [0]) (.set [0]) nine,
  digitSets (.set [0]) (.set [0]) (.set [0])]

theorem clockAlts_cover (r : Ram) : ∃ l ∈ clockAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
  by_cases h : r 0x787 = 0
  · exact ⟨_, List.mem_cons_self, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, h]⟩
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
    exact ⟨mem_allBytes _, by simpa using h⟩

theorem nine_mem {u : UInt8} (h : u ≤ 9) (h0 : u ≠ 0) : nine.mem u = true := by
  simp only [nine, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  rw [UInt8.le_iff_toNat_le, show (9 : UInt8).toNat = 9 from rfl] at h
  have h0 : u.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.1 e)
  exact ⟨u.toNat - 1, by omega, by rw [show u.toNat - 1 + 1 = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

theorem digitAlts_cover {r : Ram} (d : Decimal r) : ∃ l ∈ digitAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
  obtain ⟨d1, d2, d3⟩ := d
  have z {u : UInt8} (h : u = 0) : (VS.set [0]).mem u = true := by simp [VS.mem, h]
  have go {a b c : VS} (h1 : a.mem (r 0x7F8) = true) (h2 : b.mem (r 0x7F9) = true) (h3 : c.mem (r 0x7FA) = true) :
      ∀ d ∈ digitSets a b c, d.2.mem (r d.1) = true := by
    intro d hd
    simp only [digitSets, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  by_cases h1 : r 0x7F8 = 0
  · by_cases h2 : r 0x7F9 = 0
    · by_cases h3 : r 0x7FA = 0
      · exact ⟨digitSets (.set [0]) (.set [0]) (.set [0]), by simp [digitAlts], go (z h1) (z h2) (z h3)⟩
      · exact ⟨digitSets (.set [0]) (.set [0]) nine, by simp [digitAlts], go (z h1) (z h2) (nine_mem d3 h3)⟩
    · exact ⟨digitSets (.set [0]) nine tenSet, by simp [digitAlts], go (z h1) (nine_mem d2 h2) (ten_mem.2 d3)⟩
  · exact ⟨digitSets nine tenSet tenSet, by simp [digitAlts], go (nine_mem d1 h1) (ten_mem.2 d2) (ten_mem.2 d3)⟩

#print axioms resetJoint
end Smb.Level.Play

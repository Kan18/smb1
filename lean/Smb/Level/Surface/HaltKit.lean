import Smb.Level.Surface.NearKit
import Smb.Level.Surface.Last
import Smb.Level.Play.SmallKit
import Smb.Level.Play.Stretch

/-!
# What `last` supplies to a frame from normal control

As `nearKit`, but he is short of pixel 3196 only, so he may touch the pole, so one more band (`reach`).
-/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Bound.SpeedLink (HC hc)

theorem last_push : last.pushOk = true := by native_decide

/-- As `bands`, up to pixel 3195. -/
def reach : List Cells :=
  [[(0x6D, .set [0xA]), (0x86, bytes (Play.within 0x78 0xFF))], [(0x6D, .set [0xB]), (0x86, bytes (Play.within 0 0xDF))],
    [(0x6D, .set [0xB]), (0x86, bytes (Play.within 0xE0 0xFF))], [(0x6D, .set [0xC]), (0x86, bytes (Play.within 0 0x7B))]]

theorem in_reach {y : Ram} (low : 2683 ≤ Scroll.screen y) (hi : Scroll.screen y < 0xFF00) (h : place y = 65535 ∨ place y < 3196)
    (s : shown (hc y) = true) : ∃ l ∈ reach, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have a := place_split y
  have b := shown_right s (by omega) hi
  have h : place y < 3196 := by omega
  have hx := (y 0x86).toNat_lt
  have k {n : Nat} {v : UInt8} (e : v.toNat = n) : v = n.toUInt8 := by rw [← e]; exact UInt8.ofNat_toNat.symm
  have m {u : UInt8} {p q : UInt8} (h1 : p.toNat ≤ u.toNat) (h2 : u.toNat ≤ q.toNat) : (bytes (Play.within p q)).mem u = true :=
    mem_bytes.2 (within_iff.2 ⟨h1, h2⟩)
  have fin {l : Cells} (hl : l ∈ reach) {p : UInt8} {v : VS} (e : l = [(0x6D, .set [p]), (0x86, v)]) (hp : y 0x6D = p) (hv : v.mem (y 0x86) = true) :
      ∃ l ∈ reach, ∀ d ∈ l, d.2.mem (y d.1) = true := by
    refine ⟨l, hl, fun d hd => ?_⟩
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, hp]
    · exact hv
  rcases (by omega : (y 0x6D).toNat = 0xA ∨ (y 0x6D).toNat = 0xB ∨ (y 0x6D).toNat = 0xC) with e | e | e
  · exact fin (l := _) List.mem_cons_self rfl (k e) (m (show 0x78 ≤ _ by omega) (show _ ≤ 0xFF by omega))
  · by_cases w : (y 0x86).toNat ≤ 0xDF
    · exact fin (l := _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl (k e) (m (Nat.zero_le _) w)
    · exact fin (l := _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (k e) (m (show 0xE0 ≤ _ by omega) (show _ ≤ 0xFF by omega))
  · exact fin (l := _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl (k e)
      (m (Nat.zero_le _) (show _ ≤ 0x7B by omega))

theorem last_dry (r : Ram) (m : last.Mem r) : r 0x74E ≠ 0 := by
  have h : (gAt last.G 0x74E).sub (.set [1]) = true := by native_decide
  have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
  rw [this]; decide
theorem last_ten (r : Ram) (m : last.Mem r) : (r 0x70D).toNat ≤ 9 :=
  Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

set_option maxHeartbeats 2000000 in
def lastKit : last.Kit 2683 0 where
  lim := last_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := last_push
  scroll := last_scroll
  free := by native_decide
  need := fun _ => True
  fits := fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩
  loads := Area.loads last_loader
  keeps := by native_decide
  watch := False
  stage _ _ := trivial
  room h := h.elim
  lane := 3196
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint last
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint last last_limits last_puts
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := reach
  spots _ low hi h s := in_reach low hi h s
  dry := last_dry
  ten := last_ten

/-- As in `lastOpen`, and on the pole. -/
def endS (e : UInt8) : Box := tailBox [] e [(0x70B, .set [0])] [(0x747, .set [0]), (0x756, .set [0])]
def lastS : List Box := ([3, 6, 8, 4] : List UInt8).map endS
def stS : Cells := stOpen ++ [(0x746, .set [0])]

/-! ## Behind the enemies -/

/-- `hitCut`, and what does not kill him finds him in normal control. -/
def onlyCut (g : Global) (vs : List UInt8) : Cut :=
  { hitCut g vs with pre := fun b => (hitCut g vs).pre b && (b.a.sub (.set [0xB]) || (known g b 0x0E).sub (.set [8])) }

def onlyJoint (vs : List UInt8) (hf : last.puts (hitCells vs) = true) : Joint last where
  cut := onlyCut last.G vs
  eff r r' := Struck vs r r' ∧ (r' 0x0E = 0xB ∨ r 0x0E = 8)
  sound := by
    intro x c hpc hpre f _
    obtain ⟨hpre, hS⟩ := Bool.and_eq_true _ _ ▸ hpre
    have hh := f.hold
    rcases Bool.or_eq_true _ _ ▸ hS with hB | h8
    · have a : c.p.regs.a = 0xB := by simpa [VS.mem] using VS.sub_sound hB hh.a
      have hp := hpre
      simp only [hitCut, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
      let y : Box := { x with a := .set [0xB] }
      have fy : last.Fit y c := { f with hold := { hh with a := by simp [y, VS.mem, a] } }
      have m : (0xB : UInt8) ∈ vs := by have := VS.sub_sound p3 hh.a; rw [a] at this; simpa [VS.mem] using this
      have py : (hitCut last.G [0xB]).pre y = true := by
        simp only [hitCut, Bool.and_eq_true]
        refine ⟨⟨⟨⟨p1, p2⟩, by simp [y, VS.sub, VS.mem]⟩, p4⟩, ?_⟩
        rcases Bool.or_eq_true _ _ ▸ p5 with h | h
        · have := hh.a; rw [a] at this; rw [this] at h; cases h
        · exact Bool.or_eq_true _ _ ▸ .inr h
      refine ((hitJoint last last_limits [0xB] (puts_hit hf m)).sound (x := y) hpc py fy trivial).mono fun c' h => ?_
      obtain ⟨⟨z, hz, fz⟩, h, sv⟩ := h
      have h : Struck [0xB] c.p.ram c'.p.ram := h
      have e : c'.p.ram 0x0E = 0xB := List.mem_singleton.1 h.1
      refine ⟨⟨z, ?_, fz⟩, ⟨⟨by rw [e]; exact m, h.2⟩, .inl e⟩, sv⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      exact List.mem_map.2 ⟨v, by rw [List.mem_singleton.1 hv]; exact m, rfl⟩
    · have e8 : c.p.ram 0x0E = 8 := by simpa [VS.mem] using VS.sub_sound h8 (known_mem hh 0x0E)
      exact ((hitJoint last last_limits vs hf).sound hpc hpre f trivial).mono fun c' h => ⟨h.1, ⟨h.2.1, .inr e8⟩, h.2.2⟩

/-- At the end: he is small, or not in normal control. -/
def altsS : List Cells := [[(0x756, .set [0])], [(0x0E, .set [3, 4, 5, 6, 9, 0xB])]]
/-- `$B8A8`, `lda #5`, `sta $0E`: the slide is over. -/
def slideFam : List Family := [⟨[(0x0E, 0x0E)], [⟨[], [[(0x0E, .set [5])]]⟩]⟩]
theorem slide_ok : last.familiesOk headHints .top 0xB8A8 0xB8AC 0xF7 slideFam = true := by native_decide
def slideJ : Joint last := stretchJoint last slide_ok [(0x0E, 0x0E)] [] [[(0x0E, .set [5])]] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ _ => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil⟩
def tailS : List (Station last) :=
  [(.opt, onlyJoint [9, 0xB] lastKit.hitO, struckMode), (.opt, hitJoint last last_limits [0xB] lastKit.hitB, struckMode),
    (.opt, slideJ, foes [0x70B, 0x756] []),
    (.must, factJoint last last_limits 0xAF6D altsS, foes [0x70B, 0x756] []), (.must, lastKit.loadJ, foes [0x70B, 0x756] [])]

/-- The check of the second half for one value of `$0E` at the enemies. -/
def tailOk (e : UInt8) : Prop := ∃ h, last.tripOk h none none openMode (cuts2 tailS) [endS e] [] = true

end Smb.Level.Surface.Halt

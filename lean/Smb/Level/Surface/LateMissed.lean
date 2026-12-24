import Smb.Level.Surface.LateMiss0A
import Smb.Level.Surface.LateMiss0B
import Smb.Level.Surface.LateMiss0C
import Smb.Level.Surface.LateMiss1A
import Smb.Level.Surface.LateMiss1B
import Smb.Level.Surface.LateMiss1C

/-! # `PlayerEnemyCollision` leaves everything alone when the boxes lie apart (see `LateMiss`) -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- Both edges of the enemy's box are left of Mario's left edge, or the enemy is partly off the screen. -/
def Apart (r : Ram) (k : Foe) : Prop :=
  r (unseen k) ≠ 0 ∨ (r (boxLeft k)).toNat < (r 0x4AC).toNat ∧ (r (boxRight k)).toNat < (r 0x4AC).toNat ∧
    (r 0x4AC).toNat ≤ 242 ∧ (r 0x4AC).toNat ≤ (r 0x4AE).toNat ∧ (r 0x4AE).toNat < (r 0x4AC).toNat + 16

theorem mem_span {a b : Nat} {v : UInt8} (h : a ≤ v.toNat) (h' : v.toNat < b) : (VS.set (span a b)).mem v = true := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, span, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true]
  exact ⟨v.toNat, ⟨v.toNat_lt, h, h'⟩, UInt8.ofNat_toNat⟩

theorem late_unseen : ([0, 1] : List Foe).all (fun k => (gAt late.G (unseen k)).sub (.set [0, 1, 4, 8, 0x40, 0x44, 0x48])) = true := by native_decide

/-- **The call at `$C8F7`** for slot 0 or 1 when its box is apart from Mario's: it returns to `$C8FA`, and every cell but `$00`-`$07`, the
stack below the call and `Enemy_CollisionBits` of the slot is as before. -/
theorem missed {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram)
    (a : Apart c.p.ram k) : Thru late.spec V c fun c' => Here 0xC8FA 0xF7 (.set [k.x]) c' ∧ ∀ a ∈ missKept k, c'.p.ram a = c.p.ram a := by
  have low := List.all_eq_true.1 missKept_low k hk
  have use {cs : List Case} (ok : missOk k cs = true) {l : Cells} (hq : tailCase (missTail k) l [[]] ∈ cs) (g : Has l c.p.ram) :=
    (across ok low hq h ((g.app t).sort)).mono fun c' ⟨a, _, b⟩ => (⟨a, b⟩ : Here 0xC8FA 0xF7 (.set [k.x]) c' ∧ ∀ a ∈ missKept k, c'.p.ram a = c.p.ram a)
  rcases a with a | ⟨l, r, hi, le, wide⟩
  · refine use (List.all_eq_true.1 unseen_ok k hk) (List.mem_singleton.2 rfl) fun d hd => ?_
    obtain rfl := List.mem_singleton.1 hd
    have := VS.sub_sound (List.all_eq_true.1 late_unseen k hk) (h.mem.glob _)
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    exact this.resolve_left a
  · obtain ⟨q, hq, g⟩ : ∃ q ∈ below (c.p.ram 0x4AC).toNat, Has (apartC k (c.p.ram 0x4AC).toNat q) c.p.ram := by
      have cells {q : (Nat × Nat) × (Nat × Nat)} (h1 : q.1.1 ≤ (c.p.ram (boxLeft k)).toNat) (h2 : (c.p.ram (boxLeft k)).toNat < q.1.2)
          (h3 : q.2.1 ≤ (c.p.ram (boxRight k)).toNat) (h4 : (c.p.ram (boxRight k)).toNat < q.2.2) : Has (apartC k (c.p.ram 0x4AC).toNat q) c.p.ram := by
        intro d hd
        simp only [apartC, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact mem_span h1 h2
        · exact mem_span h3 h4
        · simp [VS.mem]
        · exact mem_span le wide
      unfold below
      split
      · exact ⟨_, List.mem_singleton.2 rfl, cells (Nat.zero_le _) l (Nat.zero_le _) r⟩
      · by_cases x : (c.p.ram (boxLeft k)).toNat < 128 <;> by_cases y : (c.p.ram (boxRight k)).toNat < 128
        · exact ⟨((0, 128), (0, 128)), by simp, cells (Nat.zero_le _) x (Nat.zero_le _) y⟩
        · exact ⟨((0, 128), (128, _)), by simp, cells (Nat.zero_le _) x (by simpa using y) r⟩
        · exact ⟨((128, _), (0, 128)), by simp, cells (by simpa using x) l (Nat.zero_le _) y⟩
        · exact ⟨((128, _), (128, _)), by simp, cells (by simpa using x) l (by simpa using y) r⟩
    have at_ {lo n : Nat} (h1 : lo ≤ (c.p.ram 0x4AC).toNat) (h2 : (c.p.ram 0x4AC).toNat < lo + n) :
        tailCase (missTail k) (apartC k (c.p.ram 0x4AC).toNat q) [[]] ∈ missCases k lo n :=
      List.mem_flatMap.2 ⟨(c.p.ram 0x4AC).toNat - lo, List.mem_range.2 (by omega), by
        rw [Nat.add_sub_cancel' h1]; exact List.mem_map.2 ⟨q, hq, rfl⟩⟩
    have pos : 1 ≤ (c.p.ram 0x4AC).toNat := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    by_cases x : (c.p.ram 0x4AC).toNat < 129
    · rcases hk with rfl | rfl
      · exact use miss0A (at_ (by omega) (by omega)) g
      · exact use miss1A (at_ (by omega) (by omega)) g
    · by_cases y : (c.p.ram 0x4AC).toNat < 186
      · rcases hk with rfl | rfl
        · exact use miss0B (at_ (by omega) (by omega)) g
        · exact use miss1B (at_ (by omega) (by omega)) g
      · rcases hk with rfl | rfl
        · exact use miss0C (at_ (by omega) (by omega)) g
        · exact use miss1C (at_ (by omega) (by omega)) g

/-- The cells the brief asks for are among those kept. -/
theorem missKept_mario : ([0, 1] : List Foe).all (fun k => [0x0E, 0x1D, 0x57, 0x6D, 0x86, 0x9F, 0xB5, 0xCE, 0x400, 0x416, 0x433, 0x754, 0x756, 0x79E, 0x79F].all
  ((missKept k).contains ·)) = true := by native_decide

#print axioms missed
end Smb.Level.Surface

import Smb.Level.Play.BounceRun

/-!
# A struck block's tile is put back

`BlockObjMT_Updater`, called at `$AF19`, for any area that passes the check `putsOk`. It puts back the tile of a slot whose flag `$3EC+k` is set, but only if the first picture buffer is empty
(`$301` = 0), and the second slot's turn comes first. Whatever the buffer holds, a flag is never set here.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What the updater does with the two flags. -/
structure Put (r r' : Ram) : Prop where
  less : ∀ k : Two, r' (nth 0x3EC k) = 0 ∨ r' (nth 0x3EC k) = r (nth 0x3EC k)
  one : r 0x300 = 0 → r 0x301 = 0 → r (nth 0x3EC 0) = 0 ∧ r (nth 0x3EC 1) = 0 ∨ ∃ k, r (nth 0x3EC k) ≠ 0 ∧ r' (nth 0x3EC k) = 0

def bitsC (u v : UInt8) : Cells := [(0x3EC, .set [u]), (0x3ED, .set [v])]
def upto (u : UInt8) : List UInt8 := if u = 0 then [0] else [0, u]
/-- The buffer is empty. -/
def freeCase (u v : UInt8) : Case := ⟨[(0x300, .set [0]), (0x301, .set [0])] ++ bitsC u v, [if v = 0 then bitsC 0 0 else [(0x3EC, .set (upto u)), (0x3ED, .set [0])]]⟩
/-- Nothing is known of it. -/
def someCase (u v : UInt8) : Case := ⟨bitsC u v, [[(0x3EC, .set (upto u)), (0x3ED, .set (upto v))]]⟩
/-- What the updater writes: scratch, the stack, the buffer, the flags, a counter, the map. -/
def putW : List (UInt16 × UInt16) := [(0, 8), (0x1EC, 0x1F9), (0x300, 0x33F), (0x3EC, 0x3ED), (0x3F0, 0x3F0), (0x500, 0x6FF)]
def bitPairs : List (UInt8 × UInt8) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def putHints : String := "\ntrack 3ec 3ed\ntrack 300 301\ntrack 340\ntrack 773\n"
/-- Checked by running it. -/
def _root_.Smb.Level.Play.Area.putsOk (A : Area) (hints : String) : Bool :=
  A.crossOk (hints ++ putHints) .top .top 0xAF19 0xAF1C 0xF9 (bitPairs.map (fun p => (putW, freeCase p.1 p.2)) ++ bitPairs.map fun p => (putW, someCase p.1 p.2))

theorem bit_pair {u v : UInt8} (hu : u ∈ ([0, 1] : List UInt8)) (hv : v ∈ ([0, 1] : List UInt8)) : (u, v) ∈ bitPairs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

theorem both {P : Two → Prop} (h0 : P 0) (h1 : P 1) : ∀ k, P k := fun k => by
  match k with
  | 0 => exact h0
  | 1 => exact h1

/-- **The updater's turn.** -/
theorem _root_.Smb.Level.Play.Area.put_back {A : Area} (kn : A.bouncy = true) {hints : String} (ok : A.putsOk hints = true) {c : Plan.Core} (h : At 0xAF19 0xF9 c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (mem : A.Mem c.p.ram) : Thru A.spec V c fun c' => A.Across 0xAF1C 0xF9 putW c.p.ram c' ∧ Put c.p.ram c'.p.ram := by
  have bit (k : Two) : c.p.ram (nth 0x3EC k) ∈ ([0, 1] : List UInt8) := by
    have := List.all_eq_true.1 kn k (two_mem k)
    simp only [Bool.and_eq_true] at this
    exact set_mem.1 (VS.sub_sound this.2 (mem.glob _))
  have b0 : c.p.ram 0x3EC ∈ ([0, 1] : List UInt8) := bit 0
  have b1 : c.p.ram 0x3ED ∈ ([0, 1] : List UInt8) := bit 1
  have pair := bit_pair b0 b1
  have up {u v : UInt8} (h : v ∈ upto u) : v = 0 ∨ v = u := by
    unfold upto at h
    split at h
    · exact .inl (List.mem_singleton.1 h)
    · simpa using h
  by_cases free : c.p.ram 0x300 = 0 ∧ c.p.ram 0x301 = 0
  · refine (Area.cross ok (q := freeCase (c.p.ram 0x3EC) (c.p.ram 0x3ED)) (List.mem_append_left _ (List.mem_map.2 ⟨_, pair, rfl⟩)) h hf rfl (fun d hd => ?_) mem).mono ?_
    · simp only [freeCase, bitsC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact one_mem.2 free.1
      · exact one_mem.2 free.2
      · exact one_mem.2 rfl
      · exact one_mem.2 rfl
    · rintro c' ⟨a, _, q, hq, post⟩
      obtain rfl := List.mem_singleton.1 hq
      refine ⟨a, ?_⟩
      by_cases z : c.p.ram 0x3ED = 0
      · rw [ite_eq_left z] at post
        have p0 : c'.p.ram 0x3EC = 0 := one_mem.1 (post (0x3EC, .set [0]) (by simp [bitsC]))
        have p1 : c'.p.ram 0x3ED = 0 := one_mem.1 (post (0x3ED, .set [0]) (by simp [bitsC]))
        refine ⟨both (.inl p0) (.inl p1), fun _ _ => ?_⟩
        by_cases z0 : c.p.ram 0x3EC = 0
        · exact .inl ⟨z0, z⟩
        · exact .inr ⟨0, z0, p0⟩
      · rw [ite_eq_right z] at post
        have p1 : c'.p.ram 0x3ED = 0 := one_mem.1 (post (0x3ED, .set [0]) (by simp))
        exact ⟨both (up (set_mem.1 (post (0x3EC, .set (upto (c.p.ram 0x3EC))) (by simp)))) (.inl p1), fun _ _ => .inr ⟨1, z, p1⟩⟩
  · refine (Area.cross ok (q := someCase (c.p.ram 0x3EC) (c.p.ram 0x3ED)) (List.mem_append_right _ (List.mem_map.2 ⟨_, pair, rfl⟩)) h hf rfl (fun d hd => ?_) mem).mono ?_
    · simp only [someCase, bitsC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact one_mem.2 rfl
    · rintro c' ⟨a, _, q, hq, post⟩
      obtain rfl := List.mem_singleton.1 hq
      exact ⟨a, both (up (set_mem.1 (post (0x3EC, .set (upto (c.p.ram 0x3EC))) (by simp)))) (up (set_mem.1 (post (0x3ED, .set (upto (c.p.ram 0x3ED))) (by simp)))),
        fun x y => absurd ⟨x, y⟩ free⟩

#print axioms Area.put_back
end Smb.Level.Play.Bounce

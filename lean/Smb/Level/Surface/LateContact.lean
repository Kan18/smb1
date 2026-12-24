import Smb.Level.Surface.LateMissed
import Smb.Level.Surface.LateFrame
import Smb.Routine.EnemyBox

/-!
# No contact at the pole

Mario's box and the enemy's come from the ROM's table `$E1FD`: his left edge is 2 or 3 pixels right of his place, the enemy's right edge at most 14
right of its own. So 13 pixels between the two places are enough, and `Herd` gives 17 for a contact at pixel 3140 (`Herd.far`: from pixel 3136 on).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Routine Smb.Routine.EnemyBox

/-- His box as `BoundingBoxCore` leaves it, for the place `m` on a screen from `s` on. -/
def HisBox (r : Ram) (m s : UInt16) : Prop :=
  r 0x4AC = (m - s).toUInt8 + 2 ∧ r 0x4AE = (m - s).toUInt8 + 14 ∨ r 0x4AC = (m - s).toUInt8 + 3 ∧ r 0x4AE = (m - s).toUInt8 + 13

/-- `BoundingBoxCore` for him (`bbcRam` is its result by `boundingBoxCore_call_player`), with one of the three rows for his size. -/
theorem his_box {prg : UInt16 → UInt8} {r : Ram} {m s : UInt16} (ht : CodeAt prg 0x61FD boxData) (h : r 0x3AD = (m - s).toUInt8)
    (hc : r 0x499 = 0 ∨ r 0x499 = 1 ∨ r 0x499 = 2) : HisBox (bbcRam 0 0 0xF5 prg r) m s := by
  simp only [CodeAt, boxData, UInt16.reduceAdd] at ht
  have i1 : absIdx 0x499 0 = 0x499 := by decide
  have i2 : absIdx 0x3AD 0 = 0x3AD := by decide
  have l : ∀ v, bbcRow r 0 = v → bbcRam 0 0 0xF5 prg r 0x4AC = r 0x3AD + bbData prg 0xE1FD v ∧ bbcRam 0 0 0xF5 prg r 0x4AE = r 0x3AD + bbData prg 0xE1FF v := by
    rintro v rfl
    constructor
    · simp only [bbcRam, i2]; rfl
    · simp only [bbcRam, i2]; rfl
  have row : bbcRow r 0 = r 0x499 <<< 2 := by rw [bbcRow, i1]
  unfold HisBox
  rcases hc with e | e | e <;> rw [e] at row
  · obtain ⟨a, b⟩ := l 0 (row.trans (by decide))
    rw [a, b, h, show bbData prg 0xE1FD 0 = 2 by simp [bbData, ht], show bbData prg 0xE1FF 0 = 14 by simp [bbData, ht]]
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨a, b⟩ := l 4 (row.trans (by decide))
    rw [a, b, h, show bbData prg 0xE1FD 4 = 3 by simp [bbData, ht], show bbData prg 0xE1FF 4 = 13 by simp [bbData, ht]]
    exact .inr ⟨rfl, rfl⟩
  · obtain ⟨a, b⟩ := l 8 (row.trans (by decide))
    rw [a, b, h, show bbData prg 0xE1FD 8 = 2 by simp [bbData, ht], show bbData prg 0xE1FF 8 = 14 by simp [bbData, ht]]
    exact .inl ⟨rfl, rfl⟩

/-- The two boxes lie apart: `r0` is the memory when the enemy's box was computed, `r` that at the call. -/
theorem apart_of {r0 r : Ram} {k : Foe} {x : UInt8} {m : UInt16} (his : HisBox r m (at16 (r0 0x71A) (r0 0x71C)))
    (foe : Clear r0 x (r (unseen k)) (r (boxLeft k)) (r (boxRight k))) (hm : at16 (objPage r0 x) (objX r0 x) + 13 ≤ m)
    (hs : at16 (r0 0x71A) (r0 0x71C) ≤ m) (hw : m - at16 (r0 0x71A) (r0 0x71C) ≤ 239) : Apart r k := by
  rcases foe m hm hs hw with u | ⟨l, h⟩
  · exact .inl u
  refine .inr ?_
  unfold HisBox at his
  generalize m - at16 (r0 0x71A) (r0 0x71C) = w at *
  have ww : w.toUInt8.toNat ≤ 239 := by
    have := UInt16.le_iff_toNat_le.1 hw
    rw [show (239 : UInt16).toNat = 239 from rfl] at this
    rw [UInt16.toNat_toUInt8]; omega
  rw [UInt8.lt_iff_toNat_lt] at l h
  generalize w.toUInt8 = v at *
  have a2 : (v + 2).toNat = v.toNat + 2 := by rw [UInt8.toNat_add, show (2 : UInt8).toNat = 2 from rfl]; omega
  have a3 : (v + 3).toNat = v.toNat + 3 := by rw [UInt8.toNat_add, show (3 : UInt8).toNat = 3 from rfl]; omega
  have a13 : (v + 13).toNat = v.toNat + 13 := by rw [UInt8.toNat_add, show (13 : UInt8).toNat = 13 from rfl]; omega
  have a14 : (v + 14).toNat = v.toNat + 14 := by rw [UInt8.toNat_add, show (14 : UInt8).toNat = 14 from rfl]; omega
  rcases his with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] <;> omega

/-- **The collision routine does nothing**, for a live goomba in slot 0 or 1 at least 13 pixels left of the place Mario's box was made for. -/
theorem no_contact {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {r0 : Ram} {m : UInt16} {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (his : HisBox c.p.ram m (at16 (r0 0x71A) (r0 0x71C)))
    (foe : Clear r0 (k.x + 1) (c.p.ram (unseen k)) (c.p.ram (boxLeft k)) (c.p.ram (boxRight k)))
    (hm : at16 (objPage r0 (k.x + 1)) (objX r0 (k.x + 1)) + 13 ≤ m) (hs : at16 (r0 0x71A) (r0 0x71C) ≤ m)
    (hw : m - at16 (r0 0x71A) (r0 0x71C) ≤ 239) :
    Thru late.spec V c fun c' => Here 0xC8FA 0xF7 (.set [k.x]) c' ∧ ∀ a ∈ missKept k, c'.p.ram a = c.p.ram a :=
  missed hk h t (apart_of his foe hm hs hw)

theorem at16_nat (p l : UInt8) : (at16 p l).toNat = 256 * p.toNat + l.toNat := by
  have : at16 p l = 256 * p.toUInt16 + l.toUInt16 := by unfold at16; bv_decide
  rw [this]
  have := p.toNat_lt; have := l.toNat_lt
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
  simp; omega

/-- With `Herd`, from pixel 3136 on: the goomba in slot 0 or 1 is 13 pixels to the left or more. -/
theorem Herd.far {n : Nat} {r : Ram} (h : Herd n n r) (hn : n ≤ 663) {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) (l : Has (liveC k) r) {m : UInt16}
    (hm : 3136 ≤ m.toNat) : at16 (objPage r (k.x + 1)) (objX r (k.x + 1)) + 13 ≤ m := by
  have on : r k.on = 1 := by simpa [VS.mem] using l (k.on, .set [1]) (by simp [liveC])
  have six : r k.kind = 6 := by simpa [VS.mem] using l (k.kind, .set [6]) (by simp [liveC])
  have st : (VS.set [0, 1, 2, 3, 4]).mem (r k.state) = true := l (k.state, _) (by simp [liveC])
  have low := h.short hn k (by rw [on]; decide) (by rw [six]; decide) (by
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at st
    rcases st with s | s | s | s | s <;> rw [s] <;> decide)
  have e : objPage r (k.x + 1) = r k.page ∧ objX r (k.x + 1) = r k.pixel := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [e.1, e.2, UInt16.le_iff_toNat_le, UInt16.toNat_add, at16_nat]
  unfold foeSpot at low
  simp; omega

theorem box_rom : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x48EE callCode = true ∧ codeMatches (fun a => Slice.rom (a + 0x8000)) 0x61FD boxData = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x6243 boxCode = true := by native_decide
theorem box_rows : ((gAt late.G 0x499).sub (.set [0, 1, 2]) && (gAt late.G 0x49A).sub (.set [0, 3, 9]) && (gAt late.G 0x49B).sub (.set [0, 3, 9])) = true := by
  native_decide

#print axioms his_box
#print axioms no_contact
#print axioms Herd.far
end Smb.Level.Surface

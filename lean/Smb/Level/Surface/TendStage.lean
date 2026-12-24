import Smb.Level.Surface.TendFrame
import Smb.Level.Surface.Laid
import Smb.Level.Surface.HangTick

/-!
# From `Tended` to what the tick of a grab asks for

* `Tended.flag`: the pole's flag is in the sixth slot, at the top, once the screen's left edge is at pixel `flagFrom` or further.
* `Tended.loads`: `Home.Loads 644 0` and `$73D` ≤ 31, with the edge from `loadFrom` to `loadTo`.
* `Tended.stage`: `Steer.Stage`, with the three facts of the map (`idle`, `way`, `sky`) as premises.
* `Laid.tended`: the tick, with what `Checks.next` asks for taken from `Laid`.
-/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed
open Map (Known)
open Home (taskOf)

variable {r : Ram} {c c' : Plan.Core} {i : Nat}

/-! ## Data of 1-1 -/

/-- Pixels of the screen's left edge. -/
def flagFrom : Nat := 2848
def loadFrom : Nat := 2912
def loadTo : Nat := 3204

/-- Where the loader is in state `i`. -/
theorem ends_at : ((List.range (lastCall + 1)).all fun i => decide (4 * (i + (taskOf i).toNat) + 2944 = 16 * endOf i) && (decide (poleCall < i) || decide (endOf i ≤ 200)) &&
    (decide (81 ≤ i) || decide (endOf i ≤ 204))) = true := by native_decide

theorem Placed.ends (p : Placed i r) (g : Keel 0 r) : 16 * endOf i + (r 0x73D).toNat = Scroll.screen r + 384 := by
  have e := (placed_end (List.all_eq_true.1 tended_placed i (Sheet.mem_calls.2 ⟨Nat.zero_le _, p.upTo⟩)) ((row_of p.upTo).2 p.own)).1
  have := g.gap
  omega

/-- The loader is not at the castle's end. -/
theorem far_of (g : Keel 0 r) (h : Scroll.screen r ≤ 3155) : Bed.Tail r := by
  have := g.gap
  unfold ahead Smb.Sum.column at this
  by_cases k : (r 0x725).toNat ≤ 12
  · exact .inl k
  · exact .inr ⟨UInt8.toNat_inj.1 (show _ = 13 by omega), by omega⟩

/-- **The flag.** -/
theorem Tended.flag (h : Tended r) (g : Keel 0 r) (s : flagFrom ≤ Scroll.screen r) : Known flagged r := by
  obtain ⟨i, p⟩ := h.place
  have e := p.ends g
  have f := keel_few g
  have t := List.all_eq_true.1 ends_at i (List.mem_range.2 (Nat.lt_succ_of_le p.upTo))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have a : flagFrom = 2848 := rfl
  exact p.flag (t.1.2.resolve_right fun k => by omega)

/-- **The loader.** -/
theorem Tended.loads (h : Tended r) (g : Keel 0 r) (lo : loadFrom ≤ Scroll.screen r) (hi : Scroll.screen r ≤ loadTo) : Home.Loads 644 0 r ∧ (r 0x73D).toNat ≤ 31 := by
  obtain ⟨i, p⟩ := h.place
  have e := p.ends g
  have f := keel_few g
  have t := List.all_eq_true.1 ends_at i (List.mem_range.2 (Nat.lt_succ_of_le p.upTo))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have a : loadFrom = 2912 := rfl
  have b : loadTo = 3204 := rfl
  have u := p.upTo
  have w : lastCall = 156 := rfl
  have x : Map.final = 176 := rfl
  exact ⟨⟨i, t.2.resolve_right fun k => by omega, by omega, p.own, by omega, by omega⟩, f⟩

/-- **`Steer.Stage`** in front of the tick of a grab, with the map's part as premises. -/
theorem Tended.stage (h : Tended r) (g : Keel 0 r) (lo : loadFrom ≤ Scroll.screen r) (hi : Scroll.screen r ≤ loadTo) (page : r 0xB5 ≤ 1)
    (idle : Known Home.idle r) (way : Known Home.way r) (sky : Known Home.clearSky r) : Steer.Stage r := by
  have k := h.flag g (Nat.le_trans (by decide) lo)
  obtain ⟨l, d⟩ := h.loads g lo hi
  refine ⟨idle, way, sky, l, by omega, fun d hd => ?_, by simpa [VS.mem] using k (0xD4, .set [0x30]) (by simp [flagged]), h.run, h.lock page⟩
  simp only [Home.flagSlot, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · have k := k (0x14, .set [1, 2]) (by simp [flagged])
    simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at k ⊢
    exact k.elim .inl fun k => .inr (.inl k)
  · exact k (0x1B, .set [0x30]) (by simp [flagged])

/-- **The tick**, from the map's class: whatever he does, wherever he is. -/
theorem _root_.Smb.Level.Surface.Laid.tended (K : Checks) {m : Nat} (L : Laid c) (h : Tended c.p.ram) (mode : c.p.ram 0x0E ∈ ([8, 0xA] : List UInt8)) (un : Untouched c.p.ram)
    (page : c.p.ram 0xB5 ≤ 1) (t : Tick oneOne c m c') : Tended c'.p.ram ∨ c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 ∨ c'.p.ram 0x0E = 0xB :=
  K.next (L.ride.near.1.widen near_last_area) h mode un page (far_of L.timely.keel L.screen) t

#print axioms Tended.stage
#print axioms Smb.Level.Surface.Laid.tended
end Smb.Level.Surface.Tend

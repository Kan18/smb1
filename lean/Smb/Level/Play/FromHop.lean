import Smb.Level.Play.Paced
import Smb.Exec.LaunchHop

/-!
# The launch check with frames of air, frame by frame

`Hopped`: a frame as `Paced` sees it, and what it does to the counter `a` of the frames of air still certain (0 on the ground). `FromHop c p₀ cap i x a p`: `i` frames
after a state of the start set of the check `c`; as `FromSet`, with the counter. `FromHop.first` is the first frame, `FromHop.move` every other one, `FromHop.short`
what it is for. The check is a parameter; nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.SpeedLink (speedOk)
open Smb.Bound.Opening33 (X stepX stopped)

/-! ## One frame -/

/-- The counter over a run of his routine, `$1D` being `st` at `X_Physics`. From the ground he stays there, or steps off it where `off` allows it; or he jumps, and the
counter is `air`. In the air `$1D` is not 0, and the counter goes down; from 1 he may land or not. -/
def HopRun (air : Nat) (off : Prop) (a : Nat) (st : UInt8) (a' : Nat) : Prop :=
  (a = 0 → st = 0 → a' = 0 ∨ a' = 1 ∧ off) ∧ (a = 0 → st ≠ 0 → a' = air) ∧ (a ≠ 0 → st ≠ 0 ∧ a' ∈ airAfter a)

/-- The counter over a frame without his movement. -/
def HopIdle (off : Prop) (a a' : Nat) : Prop := a' = a ∨ (a = 0 ∧ a' = 1 ∧ off) ∨ (a ≠ 0 ∧ a' ∈ airAfter a)

/-- `Paced`, with the counter from `a` to `a'`. -/
def Hopped (air : Nat) (off : Prop) (x : X) (a p : Nat) (x' : X) (a' p' : Nat) : Prop :=
  (((x' = { x with v := x'.v } ∨ x' = stopped x x'.v) ∧ (x'.v = x.v ∨ x'.v = 0) ∧ p' ≤ p + 256) ∧ HopIdle off a a') ∨
  ∃ st lr ab timer sb coll area : UInt8, ∃ y : X, HopRun air off a st a' ∧ area ≠ 0 ∧
    (st = 0 → lr = lrOf sb ∧ ab = sb &&& 0xC0) ∧ (st ≠ 0 → lr ≤ 3) ∧
    y = stepX x st lr area ab timer 8 sb coll ∧ speedOk y.v = true ∧
    (x'.v = y.v ∨ x'.v = 0) ∧ x' = stopped y x'.v ∧ p' ≤ p + allowL y.v

section
variable {air a a' p p' : Nat} {off off' : Prop} {x x' : X}

theorem HopRun.mono {st : UInt8} (h : HopRun air off a st a') (w : off → off') : HopRun air off' a st a' :=
  ⟨fun z s => (h.1 z s).imp_right fun e => ⟨e.1, w e.2⟩, h.2⟩

theorem HopIdle.mono (h : HopIdle off a a') (w : off → off') : HopIdle off' a a' :=
  h.imp_right (Or.imp_left fun e => ⟨e.1, e.2.1, w e.2.2⟩)

theorem Hopped.mono (h : Hopped air off x a p x' a' p') (w : off → off') : Hopped air off' x a p x' a' p' :=
  h.imp (fun h => ⟨h.1, h.2.mono w⟩) fun ⟨st, lr, ab, timer, sb, coll, area, y, r, h⟩ => ⟨st, lr, ab, timer, sb, coll, area, y, r.mono w, h⟩

/-- Without the counter it is a `Paced` frame. -/
theorem Hopped.paced (h : Hopped air off x a p x' a' p') : Paced x p x' p' :=
  h.imp (·.1) fun ⟨st, lr, ab, timer, sb, coll, area, y, _, h⟩ => ⟨st, lr, ab, timer, sb, coll, area, y, h⟩

/-! ## Every frame is one of the check's -/

private theorem ends_mem {y : X} {as : List Nat} (hw : x'.v = y.v ∨ x'.v = 0) (hx : x' = stopped y x'.v) (ha : a' ∈ as) :
    ((⟨ofX x', a'⟩, allowL y.v) : LS × Nat) ∈ ends (ofX y) as := by
  refine List.mem_flatMap.2 ⟨x'.v, ?_, List.mem_map.2 ⟨a', ha, ?_⟩⟩
  · show x'.v ∈ stopsOf y.v
    unfold stopsOf
    split
    · rename_i h0; rcases hw with h | h <;> simp [h, h0]
    · rcases hw with h | h <;> simp [h]
  · rw [stoppedL_eq, ← hx]; rfl

private theorem groundTo_mem {ledge q : Nat} (h : a' = 0 ∨ a' = 1 ∧ ledge ≤ q) : a' ∈ groundTo ledge q := by
  unfold groundTo
  rcases h with rfl | ⟨rfl, h⟩
  · split <;> simp
  · simp [h]

private theorem idleTo_mem {ledge q : Nat} (h : HopIdle (ledge ≤ q) a a') : a' ∈ idleTo ledge q a := by
  unfold idleTo
  split
  · rename_i a0
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact groundTo_mem (.inl (h.trans a0))
    · exact groundTo_mem (.inr h)
    · exact absurd a0 h
  · rename_i a0
    rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact h ▸ .head _
    · exact absurd h a0
    · exact .tail _ h

private theorem idleAny_mem (hx : x' = { x with v := x'.v } ∨ x' = stopped x x'.v) (hv : x'.v = x.v ∨ x'.v = 0) : (ofX x', 256) ∈ idleAny (ofX x) := by
  generalize x'.v = w at hx hv
  unfold idleAny
  rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

/-- A `Hopped` frame is a frame of the check for any gain `g` that covers his place, and gains at most 640. He may step off the ground where he has gained `ledge`. -/
theorem Hopped.succ {ledge p₀ g : Nat} (h : Hopped air (p₀ + ledge ≤ p') x a p x' a' p') (pg : p ≤ p₀ + g) :
    ∃ d, ((⟨ofX x', a'⟩, d) : LS × Nat) ∈ succHop air ledge ⟨ofX x, a⟩ g ∧ p' ≤ p + d ∧ d ≤ 640 := by
  rcases h with ⟨⟨hx, hv, hp⟩, i⟩ | ⟨st, lr, ab, timer, sb, coll, area, y, r, ha, ground, sky, hy, ok, hw, hx, hp⟩
  · refine ⟨256, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, idleAny_mem hx hv, List.mem_map.2 ⟨a', idleTo_mem (i.mono fun h => ?_), rfl⟩⟩), hp, by decide⟩
    show ledge ≤ g + 256
    omega
  · refine ⟨allowL y.v, List.mem_append_right _ ?_, hp, allowL_le ok⟩
    show _ ∈ if a = 0 then _ else _
    have up (s0 : st ≠ 0) : ofX y ∈ airAny (ofX x) := by rw [hy]; exact air_any_mem s0 (sky s0) ha
    split
    · rename_i a0
      by_cases s0 : st = 0
      · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨ofX y, ?_, ends_mem hw hx (groundTo_mem ((r.1 a0 s0).imp_right fun e => ⟨e.1, ?_⟩))⟩)
        · obtain ⟨rfl, rfl⟩ := ground s0
          subst s0
          rw [hy]; exact ground_any_mem ha
        · have := e.2
          show ledge ≤ g + allowL y.v
          omega
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨ofX y, up s0, ends_mem hw hx (List.mem_singleton.2 (r.2.1 a0 s0))⟩)
    · rename_i a0
      obtain ⟨s0, m⟩ := r.2.2 a0
      exact List.mem_flatMap.2 ⟨ofX y, up s0, ends_mem hw hx m⟩
end

/-! ## What the check gives -/

section
variable {c : HopCase}

theorem hop_parts (v : verifiedHop c = true) :
    (layersHop c)[0]! = c.st ∧ (∀ i, i < c.K → layerOkHop c (c.K - i - 1) (layersHop c)[i]! (layersHop c)[i+1]! = true) ∧
      (layersHop c)[c.K]!.isEmpty = true := by
  unfold verifiedHop at v
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  exact ⟨v.1.1, v.1.2, v.2⟩

theorem hop_step (v : verifiedHop c = true) {i : Nat} (hi : i < c.K) {s : LS} {g : Nat} (hs : (s, g) ∈ (layersHop c)[i]!.toList) {t : LS} {d : Nat}
    (ht : (t, d) ∈ succHop c.air c.ledge s g) :
    (∃ g', (t, g') ∈ (layersHop c)[i+1]!.toList ∧ g + d ≤ g') ∨ g + d + 640 * (c.K - i - 1) ≤ c.goal := by
  have hl := (hop_parts v).2.1 i hi
  simp only [layerOkHop] at hl
  rw [← Array.all_toList, List.all_eq_true] at hl
  have h := List.all_eq_true.1 (hl (s, g) hs) (t, d) ht
  simp only [stepOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inr h
  · split at h
    · rename_i r hr
      exact .inl ⟨r, toMap_mem hr, by simpa using h⟩
    · simp at h

/-- He is so far behind after `i` frames that 640 in each of the others up to the `K`-th does not beat the goal. -/
def Lost (c : HopCase) (p₀ i p : Nat) : Prop := p + 640 * c.K ≤ p₀ + 640 * i + c.goal

/-- Where he may step off the ground at the end of frame `i`: `ledge` from `p₀` on, or where nothing matters any more. -/
def Off (c : HopCase) (p₀ i p : Nat) : Prop := p₀ + c.ledge ≤ p ∨ Lost c p₀ i p

/-- `i` frames after a state of the start set of `c`, whose gains count from the place `p₀` and are at most `cap`; `a` frames of air are still certain. -/
def FromHop (c : HopCase) (p₀ cap i : Nat) (x : X) (a p : Nat) : Prop :=
  p ≤ p₀ + cap + 640 * i ∧ ((i ≤ c.K ∧ ∃ g, ((⟨ofX x, a⟩, g) : LS × Nat) ∈ (layersHop c)[i]!.toList ∧ p ≤ p₀ + g) ∨ Lost c p₀ i p)

variable {p₀ cap i a a' p p' : Nat} {x x' : X}

theorem FromHop.start (v : verifiedHop c = true) {g : Nat} (hx : ((⟨ofX x, a⟩, g) : LS × Nat) ∈ c.st.toList) (hp : p ≤ p₀ + g) (ha : p ≤ p₀ + cap) :
    FromHop c p₀ cap 0 x a p :=
  ⟨by omega, .inl ⟨Nat.zero_le _, g, by rw [(hop_parts v).1]; exact hx, hp⟩⟩

/-- **The first frame**, from the state `x`, `a` at `p₀` or before it, if it gained at most `cap`. -/
theorem FromHop.first (v : verifiedHop c = true) (first : firstHopIn c cap ⟨ofX x, a⟩ = true) (f : Hopped c.air (p₀ + c.ledge ≤ p') x a p x' a' p')
    (hp : p ≤ p₀) (near : p' ≤ p₀ + cap) : FromHop c p₀ cap 0 x' a' p' := by
  obtain ⟨d, hd, le, _⟩ := f.succ (g := 0) hp
  obtain ⟨⟨t, g⟩, ht, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 first _ hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨rfl, e⟩ := e
  exact .start v ht (by omega) near

/-- **One frame.** -/
theorem FromHop.move (v : verifiedHop c = true) (h : FromHop c p₀ cap i x a p) (f : Hopped c.air (Off c p₀ (i + 1) p') x a p x' a' p') :
    FromHop c p₀ cap (i + 1) x' a' p' := by
  obtain ⟨_, _, le, d640⟩ := f.paced.succ
  obtain ⟨far, h⟩ := h
  refine ⟨by omega, ?_⟩
  by_cases l : Lost c p₀ (i + 1) p'
  · exact .inr l
  rcases h with ⟨iK, g, hg, pg⟩ | h
  · have hi : i < c.K := by
      rcases Nat.lt_or_eq_of_le iK with h | h
      · exact h
      · have e := (hop_parts v).2.2
        simp only [Array.isEmpty_iff] at e
        rw [h, e] at hg
        simp at hg
    obtain ⟨d, hd, hp, _⟩ := (f.mono fun o => o.resolve_right l).succ pg
    rcases hop_step v hi hg hd with ⟨g', hg', le⟩ | le
    · exact .inl ⟨hi, g', hg', by omega⟩
    · exact .inr (by unfold Lost; omega)
  · exact .inr (by unfold Lost at h ⊢; omega)

/-- He is short of `q` after `i` frames. -/
theorem FromHop.short {q : Nat} (h : FromHop c p₀ cap i x a p) (h1 : p₀ + cap + 640 * c.K < q) (h2 : p₀ + 640 * i + c.goal < q + 640 * c.K) : p < q := by
  obtain ⟨far, ⟨iK, _⟩ | h⟩ := h
  · omega
  · unfold Lost at h; omega

/-- **Off the other end.** He went back by `back` at no more than 640 a frame, `cap` in the first; if that took long enough for the goal, he may step off there too. -/
theorem Off.back {back : Nat} (far : p₀ ≤ p + cap + 640 * i) (off : p + back ≤ p₀) (enough : cap + 640 * c.K ≤ c.goal + 2 * back) : Off c p₀ i p :=
  .inr (by unfold Lost; omega)
end

#print axioms FromHop.first
#print axioms FromHop.move
#print axioms FromHop.short
end Smb.Level.Play

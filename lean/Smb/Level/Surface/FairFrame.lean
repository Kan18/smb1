import Smb.Level.Surface.FairLists
import Smb.Level.Surface.FairStep

/-!
# The first half of a frame keeps `Airy`

`collides_airy`: from behind his routine to the end of the collision he stays `Aloft`, or he has taken hold of the pole.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `Airy`, and he stands, jumps or falls. -/
structure Aloft (r : Ram) : Prop extends Airy r where
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2

variable {r r' : Ram}

theorem mem_vert {i : UInt16} (h : i ∈ vert) : i ∈ flying.held := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem Aloft.kept (h : Aloft r) (e : ∀ i ∈ vert, r' i = r i) (s : r' 0x1D = r 0x1D ∨ r' 0x1D = 1 ∨ r' 0x1D = 2) : Aloft r' := by
  refine ⟨h.toAiry.keeps (fun i hi => e i (by revert i; decide)) (s.imp id fun s => by rcases s with s | s <;> rw [s] <;> decide), ?_⟩
  rcases s with s | s
  · rw [s]; exact h.state
  · exact .inr s

theorem Aloft.fly (h : Aloft r) (s : flying.Still r r') : Aloft r' :=
  h.kept (fun i hi => s.1 i (mem_vert hi)) ((s.2 (0x1D, .set [1, 2]) (List.mem_singleton.2 rfl)).imp id fun k => by simpa [VS.mem] using k)

theorem Aloft.set {w : List (UInt16 × UInt16)} {v : UInt8} (h : Aloft r) (d : Did (upFam w v) r r') (hv : v = 1 ∨ v = 0 ∨ v = 0xFE)
    (hw : ([0xCE, 0x416, 0x433, 0x709, 0x70A, 0x1D] : List UInt16).all (fun a => !inRanges w a) = true) : Aloft r' := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have e : ∀ i ∈ ([0xCE, 0x416, 0x433, 0x709, 0x70A, 0x1D] : List UInt16), r' i = r i := fun i hi =>
    same i (by revert i; decide) (by simpa using List.all_eq_true.1 hw i hi)
  have up : 0x80 ≤ r 0x9F := by simpa using mem_bytes.1 (pre (0x9F, bytes (0x80 ≤ ·)) (List.mem_singleton.2 rfl))
  have v' : r' 0x9F = v := by simpa [VS.mem] using post (0x9F, .set [v]) (List.mem_singleton.2 rfl)
  exact ⟨h.toAiry.hits up (by rw [v']; exact hv) e, by rw [e _ (by decide)]; exact h.state⟩

/-- What the cuts of the collision keep of `r0`: `Aloft` and the timers, and `$0E` = 8 unless he goes into a pipe. -/
structure Riding (r0 r : Ram) : Prop where
  aloft : Aloft r
  mode : r 0x0E = 8 ∨ r 0x0E = 3
  calm : ∀ i ∈ calm, r i = r0 i

variable {r0 : Ram}

theorem Riding.kept (h : Riding r0 r) (A : Aloft r') (k : ∀ i ∈ clock, r' i = r i) : Riding r0 r' :=
  ⟨A, by rw [k 0x0E (by decide)]; exact h.mode, fun i hi => (k i (List.mem_cons_of_mem _ hi)).trans (h.calm i hi)⟩

theorem Riding.fly (h : Riding r0 r) (s : flying.Still r r') : Riding r0 r' :=
  h.kept (h.aloft.fly s) fun i hi => s.1 i (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hi))))

theorem Riding.set {ws : List (UInt16 × UInt16)} {u : UInt8} (h : Riding r0 r) (d : Did (upFam ws u) r r') (hv : u = 1 ∨ u = 0 ∨ u = 0xFE)
    (hw : ([0xCE, 0x416, 0x433, 0x709, 0x70A, 0x1D] : List UInt16).all (fun a => !inRanges ws a) = true)
    (hc : clock.all (fun a => decide (a < 0x800) && !inRanges ws a) = true) : Riding r0 r' := by
  have k : ∀ i ∈ clock, r' i = r i := by
    obtain ⟨F, hF, _, _, _, _, same⟩ := d
    obtain rfl := List.mem_singleton.1 hF
    exact fun i hi => by
      have := List.all_eq_true.1 hc i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact same i this.1 this.2
  exact h.kept (h.aloft.set d hv hw) k

theorem Riding.land (h : Riding r0 r) (d : Did landFam r r') : Riding r0 r' := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  replace same : ∀ a, a < 0x800 → inRanges landW a = false → r' a = r a := same
  have c0 : r 0xCE = n.toUInt8 := by simpa [VS.mem] using pre (0xCE, .set [n.toUInt8]) (by simp)
  have c1 : r' 0x1D = 0 := by simpa [VS.mem] using post (0x1D, .set [0]) (by simp)
  have c2 : r' 0x9F = 0 := by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)
  have c3 : r' 0xCE = n.toUInt8 &&& 0xF0 := by simpa [VS.mem] using post (0xCE, .set [n.toUInt8 &&& 0xF0]) (by simp)
  have c4 : r' 0x433 = 0 := by simpa [VS.mem] using post (0x433, .set [0]) (by simp)
  have c5 : r' 0x0E = g := by simpa [VS.mem] using post (0x0E, .set [g]) (by simp)
  refine ⟨⟨h.aloft.toAiry.lands (by rw [c3, c0]) c2 c4 fun i hi => same i (by revert i; decide) (by revert i; decide), .inl c1⟩, ?_,
    fun i hi => (same i (by revert i; decide) (by revert i; decide)).trans (h.calm i hi)⟩
  rw [c5]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  exact hg.symm

/-- **From his routine to the end of the collision.** -/
theorem collides_airy (t : Trip false true flying (effs2 collides) r r')
    (h : Riding r0 r) : Riding r0 r' ∨ r' 0x0E = 4 := by
  have still {m : Follow} {x y : Ram} (hm : m = flying) (s : m.Still x y) (h : Riding r0 x) : Riding r0 y := by
    subst hm; exact h.fly s
  -- the cuts one by one
  have go {j : Station late} {js : List (Station late)} {m : Follow} {x : Ram} (hm : m = flying) (hj : j.2.2 = flying) (o : j.1 = .opt)
      (ef : ∀ a b, j.2.1.eff a b → Riding r0 a → Riding r0 b)
      (next : ∀ {m x}, m = flying → Trip false true m (effs2 js) x r' → Riding r0 x → Riding r0 r' ∨ r' 0x0E = 4)
      (t : Trip false true m (effs2 (j :: js)) x r') (h : Riding r0 x) : Riding r0 r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next hm t h
    · rw [o] at e; cases e
    · exact next hj t (ef a b e (still hm s h))
  have mark {a b : Ram} (e' : b = a) (h : Riding r0 a) : Riding r0 b := e' ▸ h
  refine go rfl rfl rfl (fun a b e h => mark e h) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => h.set (u := 1) e (.inl rfl) (by decide) (by decide)) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => mark e h) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => h.set (u := 0) e (.inr (.inl rfl)) (by decide) (by decide)) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => h.set (u := 0xFE) e (.inr (.inr rfl)) (by decide) (by decide)) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => ?_) (fun hm t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    have k : ∀ i ∈ vert ++ 0x1D :: clock, b i = a i := fun i hi => same i (by revert i; decide) (by revert i; decide)
    exact h.kept (h.aloft.kept (fun i hi => k i (List.mem_append_left _ hi)) (.inl (k _ (by decide)))) fun i hi => k i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  refine go hm rfl rfl (fun a b e h => mark e h) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => h.land e) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => mark e h) (fun hm t h => ?_) t h
  refine go hm rfl rfl (fun a b e h => ?_) (fun hm t h => ?_) t h
  · have k : ∀ i ∈ vert ++ 0x1D :: clock, b i = a i := fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)
    exact h.kept (h.aloft.kept (fun i hi => k i (List.mem_append_left _ hi)) (.inl (k _ (by decide)))) fun i hi => k i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  refine go hm rfl rfl (fun a b e h => mark e h) (fun hm t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (still hm t.2 h)
  · right
    have h4 : b 0x0E = 4 := by
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
    rw [t.2.1 0x0E List.mem_cons_self]; exact h4

theorem Aloft.go (h : Aloft r) (n : r 0x0E ≠ 0x0B) (z : r 0x70B = 0) (d : Fall.Dry r) (s : Stepped r r') : Aloft r' := by
  have g := s.agree ⟨h.state, Fall.walks d ⟨h.speed, h.state⟩ z⟩
  refine ⟨h.toAiry.went h.state d n g, ?_⟩
  rw [g 0x1D (by decide)]
  rcases air_goes d n h.state with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩
  · exact .inl k
  · exact .inr (.inl k)
  · rw [k]; exact h.state

theorem Aloft.sized (h : Aloft r) (d : Fall.Dry r) (s : Sizing r r') : Aloft r' := by
  have g := s.agree h.state
  refine ⟨h.toAiry.sizes h.state d g, ?_⟩
  rw [g 0x1D (by decide)]
  rcases air_sizes d h.state with ⟨k, _⟩ | ⟨_, k, _⟩
  · rw [k]; exact h.state
  · exact .inr (.inl k)

#print axioms collides_airy
#print axioms Aloft.go
#print axioms Aloft.sized
end Smb.Level.Surface.Falling

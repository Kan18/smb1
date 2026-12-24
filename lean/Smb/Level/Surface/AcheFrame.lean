import Smb.Level.Play.Ache
import Smb.Level.Surface.AcheWhole
import Smb.Level.Surface.WakeKit
import Smb.Level.Surface.GripRoute
import Smb.Level.Surface.GripTail8
import Smb.Level.Surface.LastLeg

/-!
# Where the screen stands while he is hurt

* `hurt_whole`: a frame with `$0E` = `$A` and `$747` from `$F0` to `$CA`, with `$70B` 0 or 1: whoever was `Whole` is `Whole` behind it, left of pixel `p` - 4, if he is hurt still.
* `wake_whole`: the frame in which it ends (`$747` = `$C9`): the same, wherever he is and whatever `$0E` is behind it. Also for growing (`$C5`) and a flower (`$C1`).
* The frame that hurts him is one of normal control: `near_whole`, `walk_whole`, `last_whole` ask nothing of `$0E` behind it.

The area is `last`, which has all of the surface from the exit pipe on. No number of the level is used here but those of `last` itself.
-/
namespace Smb.Level.Surface.Wake
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride Fall
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Halt (lastKit Parts)
open Smb.Level.Surface.Grip (endG tail)
open Smb.Level.Play.Ache (Aches Ached HurtMove)

variable {p : Nat} {r r' : Ram} {c : Plan.Core}

/-- What is known of him behind such a frame. -/
structure Kept (p : Nat) (r r' : Ram) : Prop where
  whole : Wide.Whole p r'
  edge : (hc r).L.toNat ≤ (hc r').L.toNat ∧ (hc r').L.toNat ≤ (hc r).L.toNat + 3
  near : Wide.dist r ≤ Wide.dist r' + 4 ∧ Wide.dist r' ≤ Wide.dist r + 4
  /-- `Steer.Shoved`. -/
  shoved : (Wide.dist r = 240 → r 0x57 = 0) → Wide.dist r' = 240 → r' 0x57 = 0
  /-- The scroll is only locked below the screen. -/
  lock : r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r' 0xB5
  right : placeR r' ≤ placeR r + 1280
  /-- `pace` is his place, or up to 2 pixels more at the screen's left edge (`Wide.pace_place`). -/
  gain : pace r' ≤ pace r + 640
  left : placeR r ≤ placeR r' + 896

/-- A frame that leaves him where he is. -/
theorem kept_drift (W : Wide.Whole p r) (D : Drift r r') (side : r' 0x785 = r 0x785) (lock : r' 0x723 = r 0x723)
    (see : r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ (r' 9 &&& 1 = 1 ∨ r' 9 = r 9)) (hp : p ≤ 65000) : Kept p r r' := by
  obtain ⟨a, b, e⟩ := Wide.dist_drift D
  have l := W.low; have u := W.high
  refine ⟨⟨D.hale W.hale, by rw [b]; exact l, by rw [b]; exact u, by rw [a, side]; exact W.seen.1, ?_⟩, by rw [b]; omega, by omega, fun S far => ?_, .inl lock, by omega, by rw [D.pace]; omega, by omega⟩
  · rcases see with s | ⟨s, o | o⟩
    · exact .inl s
    · refine .inr ⟨o, ?_⟩
      have k := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
      unfold Wide.Read at k ⊢; rw [a, side, s]; exact k
    · have k := W.seen.2
      unfold Wide.Read at k ⊢
      rw [s, D.own 0x86 (by decide), D.own 0x71C (by decide), a, side, o]; exact k
  · rcases D.speed with v | v
    · rw [v]; exact S (a.symm.trans far)
    · exact v

/-! ## Hurt, and his routine runs -/

/-- **A frame in which he is hurt and his routine runs**, whether his size changes or not. The place is asked for behind the frame or in front of it. -/
theorem hurt_whole (hp : p ≤ 65000) (E : Entry last.Between c) (u : Untouched c.p.ram) (h100 : 100 ≤ count c.p.ram) (W : Wide.Whole p c.p.ram)
    (eA : c.p.ram 0x0E = 0xA) (t : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (c'.p.ram 0x0E = 0xA → (placeR c'.p.ram + 1024 ≤ p * 256 ∨ placeR c.p.ram + 2304 ≤ p * 256) → Kept p c.p.ram c'.p.ram) := by
  have x := Area.aches last_fits E u.timer.toTimed u.task h100 ⟨eA, hB, t, W.hale.firm.falls⟩
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨one, e⟩ := x.2 m c' t
  refine ⟨one, fun eA' left => ?_⟩
  rcases e.ram.2.move eA' with same | h
  · have k {i : UInt16} (hi : i ∈ Shrink.idleM.held) := same i hi
    exact kept_drift W (.of_same fun a ha => k (by revert a; decide)) (k (by decide)) (k (by decide)) (.inr ⟨k (by decide), .inr (k (by decide))⟩) hp
  · obtain ⟨a, b, d, e, f, g⟩ := Wide.ache_all hp W h (by rw [eA]; decide)
    exact ⟨a (by omega), b, d, fun _ => e, h.lock, f, Wide.ache_pace hp W h (by rw [eA]; decide), g⟩

/-! ## It ends -/

/-- He is in normal control, or he was hit at once; and the picture's count stands still. -/
def Awake (r : Ram) : Prop := (r 0x0E = 8 ∧ r 0x747 = 0 ∨ r 0x0E ∈ Grip.hits ∧ r 0x747 = 0xFF) ∧ r 0x70B = 0

theorem Awake.same {x y : Ram} (h : Awake x) (e : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), y a = x a) : Awake y := by
  unfold Awake; rw [e 0x0E (by decide), e 0x747 (by decide), e 0x70B (by decide)]; exact h
theorem awake_tail {s : Ram} (h : Awake s) (t : Trip true true (withMore [0x755] (lockEnds (foes [0x70B] []))) (effs2 tail) s r') : Awake r' := by
  have quiet {lo : Cells} {x y : Ram} (k : (lockEnds (foes [0x70B] lo)).Still x y) (q : Awake x) : Awake y :=
    q.same fun a ha => (foes_quiet (ends_less k)).keep a (by revert a; decide)
  have struck {vs : List UInt8} (hv : ∀ v ∈ vs, v ∈ Grip.hits) {x y : Ram} (k : Play.Struck vs x y) (q : Awake x) : Awake y :=
    ⟨.inr ⟨hv _ k.1, k.2.1⟩, (k.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans q.2⟩
  have start : ∀ {x y}, (withMore [0x755] (lockEnds (foes [0x70B] []))).Still x y → Awake x → Awake y := fun k => quiet (withMore_less k).1
  have mode : ∀ m ∈ (effs2 tail).map (·.2.2), ∀ x y, m.Still x y → Awake x → Awake y := fun m hm x y k => by
    simp only [tail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    have ends {ex : List UInt16} (k : (sightEnds ex).Still x y) : Awake x → Awake y := quiet (withMore_less k).1
    have last (k : sightLast.Still x y) : Awake x → Awake y := ends (ex := [0x755]) ⟨k.1, fun d hd => k.2 d (List.mem_cons_of_mem _ hd)⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 3 exact ends (ex := [0x755]) k
    · exact ends (ex := [0x755, 0x3AD]) k
    all_goals exact last k
  have cut : ∀ j ∈ effs2 tail, ∀ x y, j.2.1 x y → Awake x → Awake y := fun j hj x y k q => by
    simp only [tail, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact struck (vs := [9, 0xA, 0xB, 0xC]) (by decide) k q
    · exact struck (vs := [0xB]) (by decide) k q
    · have k : y = x := k.1
      rw [k]; exact q
    · have k : Related x y := k
      exact q.same fun a ha => k.2 a (by revert a; decide)
    · have k : Drew x y := k
      exact q.same fun a ha => k.same a (by revert a; decide) (by revert a; decide)
    · exact struck (vs := [9, 0xA, 0xB, 0xC]) (by decide) k q
    · have k : x 0x0E = 4 := List.mem_singleton.1 k.2
      rcases q.1 with e | ⟨e, _⟩
      · rw [e.1] at k; exact absurd k (by decide)
      · rw [k] at e; exact absurd e (by decide)
    · exact struck (vs := [0xB]) (by decide) k q
    · have k : ∀ i ∈ seeAll, y i = x i := k.2
      exact q.same fun a ha => k a (by revert a; decide)
  exact Trip.inv Awake (fun m hm x y k => (List.mem_cons.1 hm).elim (fun e => by subst e; exact start k) fun hm => mode m hm x y k) cut t h

/-- The frame does not move him. `$755` is his distance, or as it was. -/
structure Woke (r r' : Ram) : Prop where
  drift : Drift r r'
  count : r' 9 = r 9 + 1
  lock : r' 0x723 = r 0x723
  side : r' 0x785 = r 0x785
  seen : Sighted r r'
  engine : Awake r'

theorem woke {s : Ram} (e8 : Awake s ∧ s 0x0E = 8) (t : Trip false true wait (effs2 head) r s) (t' : Trip true true (withMore [0x755] (lockEnds (foes [0x70B] []))) (effs2 tail) s r') : Woke r r' := by
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  have h2 : b = a := h2
  subst h2
  obtain ⟨a', b', h3, h4, t⟩ := t.goes
  have h4 : Tocked a' b' := h4
  have h5 := t.2
  have o {i : UInt16} (h : i ∈ (0x755 :: 0x723 :: 0x785 :: 0x57 :: 0x9F :: 0x433 :: 0x1D :: mine : List UInt16)) : s i = r i := by
    refine (h5.1 i (by revert i; decide)).trans ((h4.2.2.2 i (by revert i; decide) (by revert i; decide)).trans ((h1.trans h3).1 i (by revert i; decide)))
  have n : s 9 = r 9 + 1 := (h5.1 9 (by decide)).trans (h4.2.2.1.trans (congrArg (· + 1) ((h1.trans h3).1 9 (by decide))))
  obtain ⟨q, v⟩ := Grip.grip_tail (o (i := 0x755) (by decide)) t'
  refine ⟨(Drift.of_same fun i hi => o (by revert i; decide)).trans q.drift, (q.keep _ (by decide)).trans n, (q.keep _ (by decide)).trans (o (by decide)), (q.keep _ (by decide)).trans (o (by decide)), v, awake_tail e8.1 t'⟩

theorem wake_parts {e u : UInt8} (ok : HeadOk e u) : Parts last cells (st e u) (0xAEF6, [endG 8]) wait head (withMore [0x755] (lockEnds (foes [0x70B] []))) tail where
  start := start_ok
  gate := ⟨_, gate_ok⟩
  head := ⟨_, ok⟩
  tails := fun y hy => by obtain rfl := List.mem_singleton.1 hy; exact Grip.grip_tail8
  within := by simp only [st, stLast, List.map_append, List.map_cons, List.map_nil]; decide
  ext := Area.routine last_loader
  low := last_low

/-- **The frame in which an interruption ends**, in `last`. -/
theorem wake_frame {e u : UInt8} (ok : HeadOk e u) (E : Entry last.Between c) (e1 : c.p.ram 0x0E = e) (e7 : c.p.ram 0x747 = u) (z : c.p.ram 0x70B = 0) (task : c.p.ram 0x746 = 0) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧ (SightStill c.p.ram c'.p.ram ∧ Idle.Stood c.p.ram c'.p.ram ∧ c'.p.ram 0x747 = u ∨ Woke c.p.ram c'.p.ram) := by
  have x := (wake_parts ok).route E (by
      simp only [st, stLast, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, e1, e7, z, task])
    (Needs2.trivial (fun j hj r => by
      simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact True.intro) _)
    fun s _ _ _ => Needs2.trivial Grip.tail_free s
  rw [last_spec] at x
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, e'⟩ := x.2 m c' t
  refine ⟨m1, { e' with ram := e'.ram.1 }, ?_⟩
  rcases e'.ram.2 with t | ⟨s, kn, t1, t2⟩
  · obtain ⟨g, g0⟩ := withMore_less (gate_end t (by simp))
    obtain ⟨g, g1⟩ := sight_less g
    have q := waiting_quiet (locks_less g)
    exact .inl ⟨⟨⟨⟨q.keep _ (by decide), q.drift⟩, (locks_same g).1, (locks_same g).2⟩, g1⟩,
      ⟨fun a ha => g0 a (List.mem_cons_of_mem _ ha), (locks_less g).1 _ (by decide), .inl ((locks_less g).1 _ (by decide)), fun _ => g0 _ List.mem_cons_self, .inl (g0 _ List.mem_cons_self)⟩, ((locks_less g).1 _ (by decide)).trans e7⟩
  · obtain ⟨y, hy, k⟩ := kn
    obtain rfl := List.mem_singleton.1 hy
    have a8 : s 0x0E = 8 := by simpa [VS.mem] using k (0x0E, .set [8]) (by simp [endG, tailBox])
    have a7 : s 0x747 = 0 := by simpa [VS.mem] using k (0x747, .set [0]) (by simp [endG, tailBox])
    have aB : s 0x70B = 0 := by simpa [VS.mem] using k (0x70B, .set [0]) (by simp [endG, tailBox])
    exact .inr (woke ⟨⟨.inl ⟨a8, a7⟩, aB⟩, a8⟩ t1 t2)

/-- **It keeps `Whole`**, wherever he is and whatever `$0E` is behind it. -/
theorem wake_whole {e u : UInt8} (ok : HeadOk e u) (hp : p ≤ 65000) (E : Entry last.Between c) (W : Wide.Whole p c.p.ram) (e1 : c.p.ram 0x0E = e) (e7 : c.p.ram 0x747 = u)
    (z : c.p.ram 0x70B = 0) (task : c.p.ram 0x746 = 0) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧ Kept p c.p.ram c'.p.ram := by
  have x := wake_frame ok E e1 e7 z task
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, E', h⟩ := x.2 m c' t
  refine ⟨m1, E', ?_⟩
  rcases h with ⟨h, _⟩ | h
  · exact kept_drift W h.still.drift h.side h.lock (.inr ⟨h.seen, .inr h.still.count⟩) hp
  · exact kept_drift W h.drift h.side h.lock (h.seen.imp id fun k => ⟨k.1, .inl k.2.1⟩) hp

/-- **An injury ends.** -/
theorem hurt_ends (hp : p ≤ 65000) (E : Entry last.Between c) (W : Wide.Whole p c.p.ram) (eA : c.p.ram 0x0E = 0xA) (e7 : c.p.ram 0x747 = 0xC9) (z : c.p.ram 0x70B = 0)
    (task : c.p.ram 0x746 = 0) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧ Kept p c.p.ram c'.p.ram := wake_whole hurt_ok hp E W eA e7 z task

#print axioms hurt_whole
#print axioms wake_frame
#print axioms wake_whole
end Smb.Level.Surface.Wake

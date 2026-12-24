import Smb.Level.Play.ShrinkCuts
import Smb.Level.Play.Phase

/-!
# A hurt Mario while the picture shrinks: what the pieces of the frame do

The trips of `ShrinkCuts`, read as statements about cells. `s` is the state behind his routine.

* `Hit s x`: the collision. Either he is on the pole (`$0E` = 4), or his place is the same or pushed by a pixel (`Shift`), and his height and vertical speed are the same, or he hit something with his head,
  or he landed (`Air`).
* `Deep`, `Drawn`: below the screen, and the count of the picture with `$755`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-! ## Trips, station by station -/

/-- `Q` holds behind every station together with the stretch that follows it. -/
theorem Trip.run {g e : Bool} {Q : Ram → Prop} : ∀ {m : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}, (∀ y, m.Still r y → Q y) →
    (∀ s ∈ es, ∀ x y z, Q x → s.2.1 x y → s.2.2.Still y z → Q z) → Trip g e m es r r' → Q r'
  | _, [], _, _, h, _, t => h _ t.2
  | m, s :: es, r, r', h, k, t => by
    have k' := fun s' (hs : s' ∈ es) => k s' (List.mem_cons_of_mem _ hs)
    rcases t with ⟨_, t⟩ | ⟨_, _, t⟩ | ⟨a, b, s1, e, t⟩
    · exact Trip.run h k' t
    · exact h _ t
    · exact Trip.run (fun z hz => k s List.mem_cons_self a b z (h a s1) e hz) k' t

/-- The same for the first stations of a list. -/
theorem Trip.split {g e : Bool} {Q : Ram → Prop} : ∀ {m : Follow} {es es' : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}, (∀ s ∈ es, s.1 ≠ .gate) →
    (∀ y, m.Still r y → Q y) → (∀ s ∈ es, ∀ x y z, Q x → s.2.1 x y → s.2.2.Still y z → Q z) → Trip g e m (es ++ es') r r' →
      ∃ m' x, (∀ y, Follow.Still m' x y → Q y) ∧ Trip g e m' es' x r'
  | m, [], _, r, _, _, h, _, t => ⟨m, r, h, t⟩
  | m, s :: es, es', r, r', no, h, k, t => by
    have k' := fun s' (hs : s' ∈ es) => k s' (List.mem_cons_of_mem _ hs)
    have no' := fun s' (hs : s' ∈ es) => no s' (List.mem_cons_of_mem _ hs)
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s1, e, t⟩
    · exact Trip.split no' h k' t
    · exact absurd e (no s List.mem_cons_self)
    · exact Trip.split no' (fun z hz => k s List.mem_cons_self a b z (h a s1) e hz) k' t

namespace Shrink
open Smb.Level Smb.Level.Play.Idle

/-! ## The collision -/

/-- What the collision leaves alone but at the pole and at a wall: `$9F`, `$433`, `$CE` and `$1D` are told by `Air`. -/
def fixC : List UInt16 := tells.tail ++ core.filter fun a => ![0xCE, 0x9F, 0x433].contains a
/-- The same with a wall. -/
def fixP : List UInt16 := fixC.filter fun a => ![0x57, 0x6D, 0x86, 0x785].contains a
/-- The same with the pole. -/
def fixG : List UInt16 := fixP.filter fun a => ![0x33, 0x400, 0x705, 0x70F, 0x713, 0x723].contains a

/-- His head. -/
structure Up (s x : Ram) : Prop where
  y : x 0xCE = s 0xCE
  f : x 0x433 = s 0x433
  st : x 0x1D = s 0x1D ∨ x 0x1D = 1 ∨ x 0x1D = 2
  v : x 0x9F = s 0x9F ∨ 0x80 ≤ s 0x9F ∧ (x 0x9F = 0 ∨ x 0x9F = 1 ∨ x 0x9F = 0xFE)
/-- He lands: down to the row's edge. -/
structure Lands (s x : Ram) : Prop where
  low : s 0xCE < 0xCF
  y : x 0xCE = s 0xCE &&& 0xF0
  f : x 0x433 = 0
  st : x 0x1D = 0
  v : x 0x9F = 0
def Air (s x : Ram) : Prop := Up s x ∨ Lands s x
/-- The push out of a wall. -/
def Shift (s x : Ram) : Prop :=
  x 0x57 = s 0x57 ∧ x 0x6D = s 0x6D ∧ x 0x86 = s 0x86 ∨
    x 0x57 = 0 ∧ (s 0x57 &&& 0x80 = 0 ∧ Push.px x = (Push.px s + 65535) % 65536 ∨ (s 0x57 - 1) &&& 0x80 ≠ 0 ∧ Push.px x = (Push.px s + 1) % 65536)

/-- Into a pipe only as he lands. -/
def Goes (x : Ram) : Prop := x 0x0E = 0xA ∨ x 0x0E = 3 ∧ x 0x1D = 0

structure Fly (s x : Ram) : Prop where
  fix : ∀ i ∈ fixC, x i = s i
  goes : x 0x0E = 0xA
  air : Up s x
structure Feet (s x : Ram) : Prop where
  fix : ∀ i ∈ fixC, x i = s i
  goes : Goes x
  air : Air s x
structure Side (s x : Ram) : Prop where
  fix : ∀ i ∈ fixP, x i = s i
  goes : Goes x
  air : Air s x
  shift : Shift s x
structure Pole (s x : Ram) : Prop where
  fix : ∀ i ∈ fixG, x i = s i
  goes : x 0x0E = 4
def Hit (s x : Ram) : Prop := Side s x ∨ Pole s x

theorem Up.of {s x y : Ram} (h : Up s x) (a : y 0xCE = x 0xCE) (b : y 0x433 = x 0x433) (c : y 0x1D = x 0x1D ∨ y 0x1D = 1 ∨ y 0x1D = 2) (d : y 0x9F = x 0x9F) : Up s y :=
  ⟨a.trans h.y, b.trans h.f, c.elim (fun c => by rw [c]; exact h.st) .inr, by rw [d]; exact h.v⟩
theorem Air.of {s x y : Ram} (h : Air s x) (a : y 0xCE = x 0xCE) (b : y 0x433 = x 0x433) (c : y 0x1D = x 0x1D) (d : y 0x9F = x 0x9F) : Air s y :=
  h.imp (·.of a b (.inl c) d) fun h => ⟨h.low, a.trans h.y, b.trans h.f, c.trans h.st, d.trans h.v⟩
theorem Goes.of {x y : Ram} (h : Goes x) (a : y 0x0E = x 0x0E) (c : y 0x1D = x 0x1D) : Goes y := by unfold Goes; rw [a, c]; exact h
theorem Shift.of {s x y : Ram} (h : Shift s x) (a : y 0x57 = x 0x57) (b : y 0x6D = x 0x6D) (c : y 0x86 = x 0x86) : Shift s y := by
  have e : Push.px y = Push.px x := by unfold Push.px; rw [b, c]
  unfold Shift; rw [a, b, c, e]; exact h

private theorem fix_fly : ∀ i ∈ fixC, i ∈ flyM.held := by decide
private theorem fix_feet : ∀ i ∈ fixC, i ∈ feetM.held := by decide
private theorem fix_p : ∀ i ∈ fixP, i ∈ fixC := by decide
private theorem fix_g : ∀ i ∈ fixG, i ∈ fixP := by decide
private theorem fix_grip : ∀ i ∈ fixG, i ∈ gripM.held := by decide

theorem Fly.still {s x y : Ram} (h : Fly s x) (k : flyM.Still x y) : Fly s y := by
  refine ⟨fun i hi => (k.1 i (fix_fly i hi)).trans (h.fix i hi), (k.1 _ (by decide)).trans h.goes, h.air.of (k.1 _ (by decide)) (k.1 _ (by decide)) ?_ (k.1 _ (by decide))⟩
  exact (k.2 (0x1D, .set [1, 2]) (List.mem_singleton.2 rfl)).imp id fun e => by simpa [VS.mem] using e
theorem Feet.still {s x y : Ram} (h : Feet s x) (k : feetM.Still x y) : Feet s y :=
  ⟨fun i hi => (k.1 i (fix_feet i hi)).trans (h.fix i hi), h.goes.of (k.1 _ (by decide)) (k.1 _ (by decide)),
    h.air.of (k.1 _ (by decide)) (k.1 _ (by decide)) (k.1 _ (by decide)) (k.1 _ (by decide))⟩
theorem Side.still {s x y : Ram} (h : Side s x) (k : feetM.Still x y) : Side s y :=
  ⟨fun i hi => (k.1 i (fix_feet i (fix_p i hi))).trans (h.fix i hi), h.goes.of (k.1 _ (by decide)) (k.1 _ (by decide)),
    h.air.of (k.1 _ (by decide)) (k.1 _ (by decide)) (k.1 _ (by decide)) (k.1 _ (by decide)), h.shift.of (k.1 _ (by decide)) (k.1 _ (by decide)) (k.1 _ (by decide))⟩
theorem Fly.feet {s x : Ram} (h : Fly s x) : Feet s x := ⟨h.fix, .inl h.goes, .inl h.air⟩
theorem Feet.side {s x : Ram} (h : Feet s x) : Side s x :=
  ⟨fun i hi => h.fix i (fix_p i hi), h.goes, h.air, .inl ⟨h.fix _ (by decide), h.fix _ (by decide), h.fix _ (by decide)⟩⟩

/-- A store to `$9F` on the way up. -/
theorem Fly.sets {s x y : Ram} {w : List (UInt16 × UInt16)} {v : UInt8} (hv : v = 0 ∨ v = 1 ∨ v = 0xFE) (hw : (0x0E :: 0xCE :: 0x433 :: 0x1D :: fixC).all (fun a => decide (a < 0x800) && !inRanges w a) = true)
    (h : Fly s x) (d : Did (upFam w v) x y) : Fly s y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have keep : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: fixC, y i = x i := fun i hi => by
    have := List.all_eq_true.1 hw i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact same i this.1 this.2
  have p : 0x80 ≤ x 0x9F := by simpa using mem_bytes.1 (pre _ (List.mem_singleton.2 rfl))
  have e : y 0x9F = v := by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)
  refine ⟨fun i hi => (keep i (by simp [hi])).trans (h.fix i hi), (keep _ (by simp)).trans h.goes, (keep _ (by simp)).trans h.air.y, (keep _ (by simp)).trans h.air.f,
    by rw [keep 0x1D (by simp)]; exact h.air.st, .inr ⟨?_, e ▸ hv⟩⟩
  rcases h.air.v with k | k
  · rw [← k]; exact p
  · exact k.1

theorem Fly.power {s x y : Ram} (h : Fly s x) (d : Did powerFam x y) : Fly s y := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  have keep : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: 0x9F :: fixC, y i = x i := fun i hi =>
    same i ((by decide : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: 0x9F :: fixC, i < 0x800) i hi)
      ((by decide : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: 0x9F :: fixC, inRanges powerWrites i = false) i hi)
  exact ⟨fun i hi => (keep i (by simp [hi])).trans (h.fix i hi), (keep _ (by simp)).trans h.goes, h.air.of (keep _ (by simp)) (keep _ (by simp)) (.inl (keep _ (by simp))) (keep _ (by simp))⟩

theorem Feet.lands {s x y : Ram} (h : Feet s x) (d : Did landFam x y) : Feet s y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  have keep : ∀ i ∈ fixC, y i = x i := fun i hi => same i ((by decide : ∀ i ∈ fixC, i < 0x800) i hi) ((by decide : ∀ i ∈ fixC, inRanges landW i = false) i hi)
  have pE : x 0x0E = 0xA := by simpa [VS.mem] using pre (0x0E, .set [0xA]) (by simp)
  have pC : x 0xCE = n.toUInt8 := by simpa [VS.mem] using pre (0xCE, .set [n.toUInt8]) (by simp)
  have qE : y 0x0E = g := by simpa [VS.mem] using post (0x0E, .set [g]) (by simp)
  have qD : y 0x1D = 0 := by simpa [VS.mem] using post (0x1D, .set [0]) (by simp)
  have q9 : y 0x9F = 0 := by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)
  have q4 : y 0x433 = 0 := by simpa [VS.mem] using post (0x433, .set [0]) (by simp)
  have qC : y 0xCE = n.toUInt8 &&& 0xF0 := by simpa [VS.mem] using post (0xCE, .set [n.toUInt8 &&& 0xF0]) (by simp)
  have lt : x 0xCE < 0xCF := by
    rw [pC]; exact (by native_decide : ∀ n ∈ List.range 0xCF, n.toUInt8 < 0xCF) n hn
  have z : Goes y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact .inr ⟨qE, qD⟩
    · exact .inl qE
  refine ⟨fun i hi => (keep i hi).trans (h.fix i hi), z, .inr ⟨?_, ?_, q4, qD, q9⟩⟩
  · rcases h.air with k | k
    · rw [← k.y]; exact lt
    · exact k.low
  · rw [qC, ← pC]
    rcases h.air with k | k
    · rw [k.y]
    · rw [k.y]; generalize s 0xCE = u; bv_decide

theorem Feet.pushed {s x y : Ram} (h : Feet s x) (d : Push.Pushed x y) : Side s y := by
  have keep : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: 0x9F :: fixP, y i = x i := fun i hi =>
    d.1 i ((by decide : ∀ i ∈ 0x0E :: 0xCE :: 0x433 :: 0x1D :: 0x9F :: fixP, i ∉ Push.pushed) i hi)
  have e57 := h.fix 0x57 (by decide)
  have e6D := h.fix 0x6D (by decide)
  have e86 := h.fix 0x86 (by decide)
  have ep : Push.px x = Push.px s := by unfold Push.px; rw [e6D, e86]
  refine ⟨fun i hi => (keep i (by simp [hi])).trans (h.fix i (fix_p i hi)), h.goes.of (keep _ (by simp)) (keep _ (by simp)),
    h.air.of (keep _ (by simp)) (keep _ (by simp)) (keep _ (by simp)) (keep _ (by simp)), ?_⟩
  have k := d.2
  rw [e57, e6D, e86, ep] at k
  exact k

theorem Side.pole {s x y : Ram} (h : ∀ i ∈ fixG, x i = s i) (d : Did poleFam x y) : Pole s y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨fun i hi => (same i ((by decide : ∀ i ∈ fixG, i < 0x800) i hi) ((by decide : ∀ i ∈ fixG, inRanges poleW i = false) i hi)).trans (h i hi),
    by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)⟩

/-- **The collision.** -/
theorem hit_read {s x : Ram} (e : s 0x0E = 0xA) (t : Trip false true flyM (effs2 hitJs) s x) : Hit s x := by
  have t : Trip false true flyM (effs2 (hitJs.take 7) ++ (effs2 ((hitJs.drop 7).take 4) ++ effs2 (hitJs.drop 11))) s x := t
  obtain ⟨m1, a, h1, t⟩ := Trip.split (Q := Fly s) (by decide) (fun y k => (Fly.still ⟨fun _ _ => rfl, e, rfl, rfl, .inl rfl, .inl rfl⟩ k)) (fun j hj x y z q ef k => by
    simp only [effs2, hitJs, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show y = x from ef) ▸ q |>.still k
    · exact (q.sets (.inr (.inl rfl)) (by decide) ef).still k
    · exact (show y = x from ef) ▸ q |>.still k
    · exact (q.sets (.inl rfl) (by decide) ef).still k
    · exact (show y = x from ef) ▸ q |>.still k
    · exact (q.power ef).still k
    · exact (q.sets (.inr (.inr rfl)) (by decide) ef).still k) t
  obtain ⟨m2, b, h2, t⟩ := Trip.split (Q := Feet s) (by decide) (fun y k => (h1 y k).feet) (fun j hj x y z q ef k => by
    simp only [effs2, hitJs, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact (show y = x from ef) ▸ q |>.still k
    · exact (q.lands ef).still k
    · exact (show y = x from ef) ▸ q |>.still k
    · exact (show y = x from ef) ▸ q |>.still k) t
  have tail {m : Follow} {u : Ram} (h : ∀ y, m.Still u y → Side s y) (t : Trip false true m (effs2 (hitJs.drop 12)) u x) : Hit s x :=
    Trip.run (Q := Hit s) (fun y k => .inl (h y k)) (fun j hj x y z q ef k => by
      simp only [effs2, hitJs, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      have g : ∀ i ∈ fixG, x i = s i := fun i hi => q.elim (fun q => q.fix i (fix_g i hi)) fun q => q.fix i hi
      have p := Side.pole g ef
      exact .inr ⟨fun i hi => (k.1 i (fix_grip i hi)).trans (p.fix i hi), (k.1 _ (by decide)).trans p.goes⟩) t
  rcases Trip.opt (R := (pushJ : Joint passing).eff) (m' := feetM) t with t | ⟨u, v, k, ef, t⟩
  · exact tail (fun y k => (h2 y k).side) t
  · exact tail (fun y k' => ((h2 u k).pushed ef).still k') t

end Shrink
end Smb.Level.Play

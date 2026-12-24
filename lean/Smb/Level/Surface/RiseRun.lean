import Smb.Level.Surface.RiseCrown
import Smb.Level.Surface.RiseRestUp
import Smb.Level.Surface.RiseRestHit
import Smb.Level.Surface.SoleRun

/-!
# On his way up near the floor: what the collision does there

`rise_run`: from `$B15A` to `$B15D` at `$CE` = `$A2` or more, on his way up, with nothing in rows 8 to 11 that would keep his speed or end the collision (`Overhead`): his height and
speed are as they were, or he does not go up any more, or he holds the pole. The run is a trip of its own (`riseWay`), with one push at most; `RiseTrip` makes it one of `collides`.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- What is asked of the map. Nothing soft in rows 8 to 10: anywhere (`rest`, on the left); or outside the columns 202 to 207 (the castle), and his head is not there. No coin and no
hidden block in rows 8 to 11. -/
structure Overhead (r : Ram) : Prop where
  most : ∀ a ∈ headRows78, soft (r a) = false
  rest : (∀ a ∈ headRows, soft (r a) = false) ∨ r 0x6D &&& 1 = 1 ∨ r 0x86 < 0x98
  tiles : ∀ a ∈ restRows, caught (r a) = false

theorem Overhead.bare {r : Ram} (h : Overhead r) : Bare r := fun a ha => by
  have := h.tiles a (by
    simp only [restRows, headRows, brows, List.mem_append] at ha ⊢; exact .inl (ha.elim (fun h => .inl (.inr h)) .inr))
  simp only [caught, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
  exact this.1.1

/-- On his way up, between `$A2` and the floor. -/
structure Climbing (r : Ram) : Prop where
  engine : r 0x0E = 8
  one : r 0xB5 = 1
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  low : 0xA2 ≤ r 0xCE
  high : r 0xCE < 0xB5
  up : 0x80 ≤ r 0x9F

theorem firm_cells {r : Ram} (m : late.Mem r) {l : List UInt16} {p : Cells} (h : ∀ a ∈ l, soft (r a) = false) (k : Has p r) : Has (Spot.firm ⟨l, p⟩) r := by
  refine Has.app (fun d hd => ?_) k
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  refine mem_bytes.2 ?_
  have e : soft (r a) = false := h a ha
  simp only [e, Bool.not_false, Bool.and_true]; exact m.glob a

theorem crown_of {r : Ram} (m : late.Mem r) (h : Overhead r) : ∃ k, Has (crown k).firm r := by
  have two {p q : UInt8 → Bool} (hp : p (r 0x6D) = true) (hq : q (r 0x86) = true) : Has [(0x6D, areaV p 0x6D), (0x86, areaV q 0x86)] r := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact mem_bytes.2 (by rw [hp, Bool.and_true]; exact m.glob _)
    · exact mem_bytes.2 (by rw [hq, Bool.and_true]; exact m.glob _)
  by_cases o : r 0x6D &&& 1 = 1
  · have odd : (r 0x6D &&& 1 == 1) = true := by simpa using o
    by_cases h1 : r 0x86 < 0x80
    · exact ⟨1, firm_cells m h.most (two odd (by simpa using h1))⟩
    by_cases h2 : r 0x86 < 0xF8
    · exact ⟨2, firm_cells m h.most (two odd (by simpa using ⟨UInt8.not_lt.1 h1, h2⟩))⟩
    · exact ⟨3, firm_cells m h.most (two odd (by simpa using h2))⟩
  · rcases h.rest with a | e | l
    · exact ⟨0, firm_cells m a fun d hd => absurd hd List.not_mem_nil⟩
    · exact absurd e o
    · have even : (r 0x6D &&& 1 == 0) = true := by generalize r 0x6D = u at *; simp only [beq_iff_eq]; bv_decide
      by_cases h1 : r 0x86 < 0x80
      · exact ⟨4, firm_cells m h.most (two even (by simpa using h1))⟩
      · exact ⟨5, firm_cells m h.most (two even (by simpa using ⟨UInt8.not_lt.1 h1, l⟩))⟩

theorem head_has {r : Ram} {k : Fin 6} (f : Has (crown k).firm r) (s : Climbing r) (h : Has (homeC ++ bodyC) r) : Has (headC k) r := by
  intro d hd
  simp only [headC, List.append_assoc, List.cons_append] at hd
  rcases List.mem_append.1 hd with hd | hd
  · exact f d hd
  simp only [stateC, List.cons_append, List.nil_append, List.mem_cons] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | hd
  · simpa [VS.mem] using s.engine
  · simpa [VS.mem] using s.one
  · simpa [VS.mem] using s.state
  · exact mem_bytes.2 (by simpa using ⟨s.low, s.high⟩)
  · exact mem_bytes.2 (by simpa using s.up)
  · exact h d hd
theorem head_plain : ∀ k, plain (headC k ++ retC) = true := by native_decide

theorem rest_has {r : Ram} {v : VS} (m : late.Mem r) (n : ∀ a ∈ restRows, caught (r a) = false) (h : Has throughC r) (k : v.mem (r 0x9F) = true) : Has (openC v) r := by
  intro d hd
  simp only [openC, List.cons_append] at hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact k
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    refine mem_bytes.2 ?_
    simp only [n a ha, Bool.not_false, Bool.and_true]; exact m.glob a
  · exact h d hd

/-! ## The run as a trip -/

/-- A ceiling, a landing, a wall, the pole. -/
def riseWay : List Stop := [(.opt, Did (upFam one9F 1), flying), (.opt, Did lowFam, flying), (.opt, Push.Pushed, flying), (.opt, Did poleFam, gripping)]

theorem flies {m : Follow} (h : ∀ a ∈ flying.held, a ∈ m.held) (l : m.loose = flying.loose) {r r' : Ram} (s : m.Still r r') : flying.Still r r' :=
  ⟨fun a ha => s.1 a (h a ha), fun d hd => s.2 d (l ▸ hd)⟩
theorem probing_flies {r r' : Ram} : probing.Still r r' → flying.Still r r' := flies (m := probing) (fun _ => List.mem_cons_of_mem _) rfl
theorem stacked_flies {r r' : Ram} : stacked.Still r r' → flying.Still r r' := flies (m := stacked) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) rfl
theorem headW_flies {r r' : Ram} : headW.Still r r' → flying.Still r r' := flies (m := headW) (fun _ => List.mem_append_left _) rfl

/-- **One push at most**: behind the push of his feet there is neither the start of his sides nor their push. -/
theorem low_way {r e : Ram} (t : Trip false true probing (effs2 lowJs) r e) : Trip false true flying (riseWay.drop 1) r e := by
  -- behind the feet
  have pole {m : Follow} (f : ∀ {a b}, m.Still a b → flying.Still a b) {z : Ram} (t : Trip false true m (effs2 [(.opt, poleJ, gripping)]) z e) :
      Trip false true flying (riseWay.drop 3) z e := by
    rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
    · exact .inl ⟨rfl, rfl, f t.2⟩
    · exact .inr (.inr ⟨u, v, f s, k, t⟩)
  have side {m : Follow} (f : ∀ {a b}, m.Still a b → flying.Still a b) {z : Ram} (t : Trip false true m (effs2 [(.opt, sidePushJ, flying), (.opt, poleJ, gripping)]) z e) :
      Trip false true flying (riseWay.drop 2) z e := by
    rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
    · exact .inl ⟨rfl, pole f t⟩
    · exact .inr (.inr ⟨u, v, f s, k.1, pole id t⟩)
  have feet {z : Ram} (t : Trip false true probing (effs2 (lowJs.drop 1)) z e) : Trip false true flying (riseWay.drop 2) z e := by
    rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
    · rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
      · exact side probing_flies t
      · have k : v = u := k.1
        subst k
        exact Trip.after (probing_flies s) (side id t)
    · have p : Push.Pushed u v := k.1
      have q : Has stepC v := fun d hd => by
        have : d.1 ∉ Push.pushed := by revert d; decide
        rw [p.1 _ this]; exact k.2 d hd
      refine .inr (.inr ⟨u, v, probing_flies s, p, ?_⟩)
      rcases Trip.opt t with t | ⟨u', v', s', k', _⟩
      · rcases Trip.opt t with t | ⟨u', v', s', k', _⟩
        · exact pole stacked_flies t
        · -- the sides have counted `$EB` on
          have a : (VS.set [0, 7, 0xE]).mem (u' 0xEB) = true := by rw [s'.1 0xEB (by decide)]; exact q (0xEB, .set [0, 7, 0xE]) (by simp [stepC])
          have b : (VS.set [3, 5, 0xA, 0xC, 0x11, 0x13]).mem (u' 0xEB) = true := k'.2 (0xEB, .set [3, 5, 0xA, 0xC, 0x11, 0x13]) (by simp [sideEB])
          exfalso
          simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at a b
          rcases a with a | a | a <;> rw [a] at b <;> revert b <;> decide
      · -- the last call was another one, or he has landed
        exfalso
        obtain ⟨_, req, hr, k⟩ := k'
        have a : u' 0x1F4 = 0x2F := by rw [s'.1 0x1F4 (by decide)]; simpa [VS.mem] using q (0x1F4, .set [0x2F]) (by simp [stepC])
        have b : u' 0x9F = 1 := by rw [s'.1 0x9F (by decide)]; simpa [VS.mem] using q (0x9F, .set [1]) (by simp [stepC])
        simp only [pastC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have := mem_bytes.1 (k (0x1F4, _) (List.mem_singleton.2 rfl)); rw [a] at this; revert this; decide
        · have := k (0x9F, _) (List.mem_singleton.2 rfl); rw [b] at this; revert this; decide
  rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
  · exact .inl ⟨rfl, feet t⟩
  · exact .inr (.inr ⟨u, v, probing_flies s, k, feet t⟩)

/-- What a trip from his feet on leaves of his height and speed. -/
def Eased (r e : Ram) : Prop := (∀ i ∈ vert, e i = r i) ∨ e 0x9F < 0x80 ∨ e 0x0E = 4

theorem low_ends {r e : Ram} (t : Trip false true flying (riseWay.drop 1) r e) : Eased r e := by
  have fly {a b : Ram} (s : flying.Still a b) : ∀ i ∈ vert, b i = a i := still_cells s (by native_decide)
  have pole {z : Ram} (t : Trip false true flying (riseWay.drop 3) z e) : (∀ i ∈ vert, e i = z i) ∨ e 0x0E = 4 := by
    rcases Trip.opt t with t | ⟨u, v, _, k, t⟩
    · exact .inl (fly t.2)
    · right
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam u v := k
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      rw [t.2.1 0x0E List.mem_cons_self]
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
  have push {z : Ram} (t : Trip false true flying (riseWay.drop 2) z e) : (∀ i ∈ vert, e i = z i) ∨ e 0x0E = 4 := by
    rcases Trip.opt t with t | ⟨u, v, s, k, t⟩
    · exact pole t
    · have k : Push.Pushed u v := k
      exact (pole t).imp_left fun p i hi => ((p i hi).trans (k.1 i (by revert i; decide))).trans (fly s i hi)
  rcases Trip.opt t with t | ⟨u, v, _, k, t⟩
  · exact (push t).imp_right .inr
  · obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did lowFam u v := k
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
    have v0 : v 0x9F = 0 := by simpa [VS.mem] using k (0x9F, .set [0]) (by simp)
    refine .inr ((push t).imp_left fun p => ?_)
    rw [p 0x9F (by decide), v0]; decide

theorem rise_rest {v : VS} (ok : lowOk v = true) {c : Plan.Core} (h : Here 0xDCF6 0xF5 .top c) (b : Has throughC c.p.ram) (n : ∀ a ∈ restRows, caught (c.p.ram a) = false)
    (k : v.mem (c.p.ram 0x9F) = true) :
    Thru late.spec V c fun d => Here 0xB15D 0xF7 .top d ∧ Has (homeC ++ bodyC) d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Trip false true flying (riseWay.drop 1) c.p.ram d.p.ram :=
  (body_goes ok (by native_decide) (fun j hj r => by
      simp only [lowJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro) (by simp [lowJs]) h (rest_has h.mem n b k)).mono fun _ ⟨a, b, c, t⟩ => ⟨a, b, c, low_way t⟩

/-- **On his way up near the floor, nothing in the collision gives him a speed he did not have.** -/
theorem rise_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (b : Has (homeC ++ bodyC) c.p.ram) (f : Overhead c.p.ram) (s : Climbing c.p.ram) :
    Thru late.spec V c fun d => Here 0xB15D 0xF7 .top d ∧ Has (homeC ++ bodyC) d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧
      Eased c.p.ram d.p.ram ∧ Trip false true flying riseWay c.p.ram d.p.ram := by
  obtain ⟨k, g⟩ := crown_of h.mem f
  refine (body_goes (js := []) (called_ok k) (head_plain k) (by simp) (by simp) h (head_has g s b)).bind fun c1 ⟨h1, b1, s1, t1⟩ => ?_
  refine (body_goes (head_ok k) (by native_decide) (fun j hj r => by
      simp only [headJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj; exact True.intro) (by simp [headJs]) h1 b1).bind fun c2 ⟨h2, b2, s2, t2⟩ => ?_
  have k1 : headW.Still c.p.ram c1.p.ram := t1.2
  have row {x y : Ram} (t : headW.Still x y) : ∀ a ∈ restRows, y a = x a := fun a ha => t.1 a (List.mem_append_right _ ha)
  -- up to his feet: as he was, or the ceiling
  rcases Trip.opt t2 with t | ⟨u, v, q, e, t⟩
  · have t : headW.Still c.p.ram c2.p.ram := k1.trans t.2
    refine (rise_rest rest_up h2 b2 (fun a ha => by rw [row t a ha]; exact f.tiles a ha)
      (mem_bytes.2 (by rw [t.1 0x9F (by decide)]; simpa using s.up))).mono fun d ⟨h3, b3, s3, t3⟩ =>
      ⟨h3, b3, fun a ha => ((s3 a ha).trans (s2 a ha)).trans (s1 a ha), ?_, .inl ⟨rfl, Trip.after (headW_flies t) t3⟩⟩
    exact (low_ends t3).imp_left fun w i hi => (w i hi).trans (t.1 i (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hi))))))
  · have t : headW.Still v c2.p.ram := t.2
    have q := k1.trans q
    have e : Did (upFam one9F 1) u v := e
    have w : (∀ a ∈ restRows, v a = u a) ∧ v 0x9F = 1 := by
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, same⟩ := e
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨clear_of (l := restRows) same (by native_decide), by simpa [VS.mem] using k (0x9F, .set [1]) (List.mem_singleton.2 rfl)⟩
    have one : c2.p.ram 0x9F = 1 := (t.1 0x9F (by decide)).trans w.2
    refine (rise_rest rest_hit h2 b2 (fun a ha => by rw [((row t a ha).trans (w.1 a ha)).trans (row q a ha)]; exact f.tiles a ha) (by rw [one]; decide)).mono
      fun d ⟨h3, b3, s3, t3⟩ => ⟨h3, b3, fun a ha => ((s3 a ha).trans (s2 a ha)).trans (s1 a ha), ?_,
        .inr (.inr ⟨u, v, headW_flies q, e, Trip.after (headW_flies t) t3⟩)⟩
    refine .inr ((low_ends t3).elim (fun w => .inl ?_) id)
    rw [w 0x9F (by decide), one]; decide

#print axioms rise_run
end Smb.Level.Surface.Falling

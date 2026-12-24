import Smb.Level.Surface.ApproachStill
import Smb.Level.Surface.PoleStart

/-!
# At pixel 3155: his speed cells

`Round.Sane`: `$57` is a speed, `$33` and `$45` are at most 3, and `$45` follows the speed. It holds at rest and every `Paced` frame keeps it (`Sane.paced`), so `Approach` can
carry it (`Settled`). `counted_way`, `herded_counted`: `trailed_way`, `herded_trailed` with anything that depends on the count (`Counted`). `sane_way`: with the speed cells;
`at_pole`: what this says for `from_ram` and `ram_hold_far`.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Exec.Launch
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X readX stepX stopped)
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Level.Room (Risen)
open Smb.Level.Pipe (up_one)
open Smb.Level.Surface.Round (Sane)

/-! ## The speed cells -/

theorem Sane.paced {x x' : X} {p p' : Nat} (h : Sane x) (f : Paced x p x' p') : Sane x' := by
  rcases f with ⟨hx, hv, _⟩ | ⟨st, lr, ab, timer, sb, coll, area, y, _, ground, air, hy, ok, hw, hx, _⟩
  · rcases hx with hx | hx
    · rcases hv with e | e
      · rw [hx, e]; exact h
      · rw [hx, e]; exact h.zero
    · rw [hx]; exact Round.stopped_sane h.speed h.face h.md hv
  · have l : lr ≤ 3 := by
      by_cases s : st = 0
      · rw [(ground s).1]; exact lrOf_le sb
      · exact air s
    have s := Round.step_small x st lr area ab timer sb coll l h.face h.md
    rw [← hy] at s
    rw [hx]; exact Round.stopped_sane ok s.1 s.2 hw

/-- `Approach` with the speed cells. -/
def Settled (n : Nat) (x : X) (p : Nat) : Prop := Approach n x p ∧ Sane x

theorem settled : Runner 3155 1262 Settled where
  move hn h f := ⟨approaching.move hn h.1 f, Sane.paced h.2 f⟩
  short hn h := approaching.short hn h.1
  slow h := approaching.slow h.1

private theorem start_sane {x : X} (e : ofX x = start.x) : Sane x := by
  have e' : x = ⟨0, 0, 1, 0, 0, 0⟩ := by
    obtain ⟨v, f, face, md, xa, rs⟩ := x
    simp only [ofX, start, LX.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  rw [e']; exact ⟨by decide, by decide, by decide, by decide⟩

theorem _root_.Smb.Level.Room.Risen.pace {c : Plan.Core} (h : Risen c) : pace c.p.ram = 2616 * 256 := by
  simp only [Stride.pace, q32, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
    h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
  decide

/-- As long as he is in normal control, `Approach` holds with the speed cells. -/
def Tidy (k : Nat) (_ : Nat) (c : Plan.Core) : Prop := c.p.ram 0x0E = 8 → Stage Approach (1031 + k) c → Stage Settled (1031 + k) c

theorem tidy_counted : Counted Tidy where
  start {q c} _ _ h _ _ s := by
    refine s.swap fun x a => ⟨a, ?_⟩
    rw [h.pace] at a
    obtain ⟨_, _, ⟨_, g, hg, _⟩ | b⟩ := a
    · rw [show 1031 + 0 - 1031 = 0 from rfl, (rest_parts launch366_ok).1] at hg
      exact start_sane (congrArg Prod.fst (List.mem_singleton.1 hg))
    · have e1 : frames366 = 27 := rfl
      have e2 : goal366 = 7295 := rfl
      omega
  stay {k q c c'} hk x s e8 _ t h9 _ _ := (x e8 s).paused walk_checks near_checks settled (by decide) (by omega) e8 t h9
  next {k q c c'} hk x s e8 _ t _ e8' _ := by
    rcases (((x e8 s).next walk_checks near_checks settled (by decide) (by omega) (by rintro (e | e) <;> rw [e8] at e <;> cases e)).2 1 c' t).2 with ⟨_, s'⟩ | f | f
    · exact s'
    · have := f.engine; rw [e8'] at this; cases this
    · have := f.engine; rw [e8'] at this; cases this

/-- Small, in normal control and uninterrupted, or 119 pixels behind. -/
theorem Stage.sane {c : Plan.Core} (s : Stage Settled 1262 c) (e8 : c.p.ram 0x0E = 8) : Sane (readX c.p.ram) ∨ pace c.p.ram ≤ 3050 * 256 := by
  have go (b : Before Settled 1262 c.p.ram) : Sane (readX c.p.ram) ∨ pace c.p.ram ≤ 3050 * 256 := by
    rcases b with (d | d) | d | ⟨_, d | ⟨_, d⟩ | ⟨_, d⟩⟩
    · rw [e8] at d; cases d
    · rw [e8] at d; cases d
    · rw [e8] at d; cases d.1
    · rcases d with d | d | d <;> (have := d.1; rw [e8] at this; cases this)
    · have p := d.pot; unfold Pot at p; exact .inr (by omega)
    · exact .inl (d.run _ (.inl rfl)).2
  rcases s with ⟨g, _, _⟩ | g
  · exact go g.phase
  · exact go g.phase

/-! ## The legs -/

variable {b T : Nat} {Y : Nat → Cls} {X : Cls}

/-- `to_placed` with anything counted. -/
theorem to_counted (C : Counted Y) (hT : T ≤ 1910) :
    Leg oneOne T Risen1 fun q c => (Short1 q c ∧ Placed (Y 231) q c) ∨ Aside b q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_counted C (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) a (by omega) (by omega) (by omega)).mono
    (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨k, j, y, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Aside b q c :=
    ⟨.grown, by simp, n, 9624 - left c₀.p.ram + j, by omega, by omega, by omega, by omega,
      s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, _, p⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    subst e
    exact .inl ⟨⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩, s, y⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by simp, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩
  · exact .inr (gr _ rfl s dn g)

theorem counted_way (C : Counted Y) (hT : T ≤ 1910) :
    Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => (Short1 q c ∧ Placed (Y 231) q c) ∨ Aside b q c :=
  onward (onward (onward (onward to_pipe1 to_room1) (to_side1 hT)) to_risen1) (to_counted C hT)

/-- What is known of his place and speed cells at pixel 3155. -/
structure AtPole (c : Plan.Core) : Prop where
  /-- Below pixel 3153. -/
  place : pace c.p.ram < 807168
  /-- He has lost 58 frames somewhere, or his speed cells are those of an uninterrupted run. -/
  sane : Sane (readX c.p.ram) ∨ pace c.p.ram ≤ 3050 * 256

/-- **`herded_trailed` with the speed cells**, and anything counted. -/
theorem sane_way (C : Counted Y) : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c)
    fun q c => (Short1 q c ∧ Placed (fun q c => AtPole c ∧ Herd400 q c ∧ Y 231 q c) q c) ∨ Aside b q c := by
  refine Leg.comp (B := fun q c => Short1 q c ∧ 1416 ≤ q)
    ((counted_way (b := b) (trail_counted.and (tidy_counted.and (herd_carried.counted.and C))) (Nat.le_refl _)).mono (fun _ _ h => h) fun q c _ h => ?_)
    (late_short.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
  rcases h with ⟨s, p, tr, ti, h | h, y⟩ | h
  · have e8 : c.p.ram 0x0E = 8 := s.2.2.2.2.2.1
    exact .inr (.inl ⟨s, p, ⟨tr.place e8, Stage.sane (ti e8 p) e8⟩, h, y⟩)
  · exact .inl ⟨s, h⟩
  · exact .inr (.inr h)

/-! ## At the start of the count -/

/-- **At pixel 3155 he is too far away for nine frames (`ram_hold_far`, `ram_none`), or his state is `From`.** -/
theorem at_pole {c : Plan.Core} (h : AtPole c) (a : Falling.Airy c.p.ram) (i : Inside c.p.ram) (world : (hc c.p.ram).L < 0xFF00) (g : Soon.Grounded c.p.ram)
    (up : Soon.Rising c.p.ram → Soon.Sprung c.p.ram) :
    placeR c.p.ram < 807168 ∧ (placeR c.p.ram < 802688 ∨ Soon.From (footOf c.p.ram)) := by
  have e := Soon.pace_place i world
  have p := h.place
  refine ⟨by omega, ?_⟩
  rcases h.sane with s | s
  · exact .inr (Soon.from_ram a s (by omega) g up)
  · exact .inl (by omega)

#print axioms sane_way
#print axioms at_pole
end Smb.Level.Surface.Unit

import Smb.Level.Surface.WideSlow
import Smb.Level.Surface.WideLeg
import Smb.Level.Surface.IdleRoam

/-!
# From normal control by the pole to the grab, with what is carried on the way

A grab has a cost: `Hold k` says that it is `k` frames or more from there to `Door`. On the pole's left side it is 124 or more, but on its right side only 101 for a low grab, as he skips one of the
two waits of 24 frames. He gets to the right side only over the top of the pole, and then he has to fall; so what the legs here carry (`P`, `B`) may know how long ago that was.

* `free_leg`: small Mario, 9 moves of `$77F` or more behind the node of pixel 3155. `P d` is what is known of him `d` moves behind the node. He takes the pole, and the moves up to `Door` are `N + 134`
  or more (`Took`); or he is stopped (`Halted`), and then he cannot take it for 32 charges; or nothing happens. As soon as `B`, everyone else's class, holds of him he goes on there; at charge 1310
  it has to.
* `open_cost`: everyone else, from `B 0` to a node of `Rest`: here only the charges count. `B j` is what is known of him `j` charges later; the timer takes one of them in 24 at most, so of the 124
  frames that are needed behind the grab `j` charges save about `j`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Level.Room (Sinking)

variable {X : Cls} {P B Hold : Nat → Cls} {N E M q k d j : Nat} {c c' : Plan.Core} {r : Ram}

/-- He grows, takes a flower or dies, since charge 1246 or later: `$747` started at `$FF` and goes down by 1. -/
structure Halted (q : Nat) (c : Plan.Core) : Prop extends Roaming 10000 38793 q c where
  how : c.p.ram 0x0E = 0xB ∨ (c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) ∧ 1510 ≤ (c.p.ram 0x747).toNat + q

/-- He is dying, or `$747` keeps him where he is for 24 charges more. -/
def Lasts (r : Ram) : Prop := r 0x0E = 0xB ∨ (r 0x0E = 9 ∨ r 0x0E = 0xC) ∧ 225 ≤ (r 0x747).toNat

/-- Everyone else's numbers. -/
def Ripe (q : Nat) (c : Plan.Core) : Prop := 1278 ≤ q ∧ 39504 ≤ left c.p.ram + 24 * q

theorem Halted.roams (h : Halted q c) : Roams 10000 38793 q c :=
  ⟨h.toRoaming, by rcases h.how with e | ⟨e | e, _⟩ <;> rw [e] <;> decide⟩

theorem Roams.opens (h : Roams 10000 38793 q c) (r : Ripe q c) : Open q c :=
  ⟨⟨h.entry, h.aligned, h.untouched, h.up, r.1, Nat.le_trans (by decide) h.clock, r.2⟩, by simpa [Moded] using h.engine⟩

/-- Before that it is charge 1282 at most. -/
theorem Roaming.unripe (h : Roaming 10000 38793 q c) (r : ¬ Ripe q c) : q ≤ 1282 := by
  have := h.clock
  unfold Ripe at r; omega

/-! ## Counting moves -/

/-- `k` frames behind the grab the moves are `N + 134` or more. The timer's units count too: from the tenth move behind the node on, it may stand one unit lower, and 24 moves later another one;
then it has to be a move more (`stretch_cost` in `WideClose`). -/
def Took (k N E M q : Nat) (r : Ram) : Prop := ∃ n, N + 134 + (n - N + 14) / 24 ≤ n + k ∧ n + E ≤ q ∧ r 0x77F = phase n ∧ M + 1 ≤ 24 * count r + 24 + n

/-- `d` moves behind the node, or more, with `P d`; `n` is the number of all moves. -/
def Moving (P : Nat → Cls) (N E M q : Nat) (c : Plan.Core) : Prop :=
  ∃ d, 9 ≤ d ∧ N + d + E ≤ q ∧ c.p.ram 0x77F = phase (N + d) ∧ M ≤ left c.p.ram + (N + d) ∧ P d q c

/-- In normal control behind the ninth move. -/
structure Loosed (P : Nat → Cls) (N E M q : Nat) (c : Plan.Core) : Prop extends Nearing q c where
  since : 1254 ≤ q
  moves : Moving P N E M q c

/-- **What `free_leg` asks.** Nothing about `P` is asked from charge 1310 on. `stay` and `next` overlap: `P d` has to say "at most `d` moves", so it gets weaker with `d`. -/
structure Frees (X : Cls) (P Hold B : Nat → Cls) : Prop where
  /-- A paused frame. -/
  stay : ∀ {d q c c'}, q < 1310 → Nearing q c → P d q c → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → c'.p.ram 0x0E = 8 → P d (q + 1) c'
  /-- Another one. -/
  next : ∀ {d q c c'}, q < 1310 → Nearing q c → P d q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → P (d + 1) (q + 1) c'
  /-- The grab, in move `d + 1`. -/
  grab : ∀ {d q c c'}, q < 1310 → Nearing q c → 9 ≤ d → P d q c → Tick oneOne c 1 c' → Clings (q + 1) c' → ∃ k, 134 + (d + 15) / 24 ≤ d + 1 + k ∧ Hold k (q + 1) c'
  /-- In everyone else's class, at charge 1310 at the latest. -/
  ripe : ∀ {d q c}, 1310 ≤ q → Nearing q c → P d q c → B 27 q c
  along : ∀ {d q c}, P d q c → X q c
  /-- He is stopped, and has everyone else's numbers; and he will be for 24 charges more. -/
  stopped : ∀ {q c}, Halted q c → X q c → Ripe q c → Lasts c.p.ram → B 0 q c
  /-- Then he goes to a node of `Rest`. -/
  others : Leg oneOne 1910 (fun q c => ∃ j, B j q c) (Rest X)

/-- **From behind the ninth move to the grab**, or to a node of `Rest`. -/
theorem free_leg (A : CarriedOn X) (F : Frees X P Hold B) (N E M : Nat) :
    Leg oneOne 1910 (Loosed P N E M) fun q c => (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c := by
  let On : Cls := fun q c => (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c
  let I : Cls := fun q c => q ≤ 1309 ∧ (Loosed P N E M q c ∨ 1255 ≤ q ∧ ¬ Ripe q c ∧ Halted q c ∧ X q c)
  let B' : Cls := fun q c => ∃ j, B j q c
  have ends {q c} (h : Loosed P N E M q c ∨ (1255 ≤ q ∧ Halted q c ∧ X q c) ∧ (q ≤ 1283 ∨ Lasts c.p.ram)) : I q c ∨ B' q c := by
    rcases h with h | ⟨⟨a, h, x⟩, u⟩
    · by_cases l : 1310 ≤ q
      · obtain ⟨d, _, _, _, _, p⟩ := h.moves
        exact .inr ⟨_, F.ripe l h.toNearing p⟩
      · exact .inl ⟨by omega, .inl h⟩
    · by_cases r : Ripe q c
      · exact .inr ⟨_, F.stopped h x r (u.elim (fun l => h.how.imp id fun k => ⟨k.1, by have := k.2; omega⟩) id)⟩
      · exact .inl ⟨by have := h.toRoaming.unripe r; omega, .inr ⟨a, r, h, x⟩⟩
  have rest : Leg oneOne 1910 B' On := F.others.mono (fun _ _ h => h) fun _ _ _ h => .inr h
  have main : Leg oneOne 1910 I On := by
    refine Leg.comp (B := B') (E := On) (Leg.of_inv I (fun _ _ h => h) (fun q c hq h => ?_) fun q c n c' hq ⟨q2, h⟩ t _ => ?_) rest
    · exact ((h.2.elim (·.toNearing.roams) (·.2.2.1.roams)).next (by decide) hq).1
    have R : Roams 10000 38793 q c := h.elim (·.toNearing.roams) (·.2.2.1.roams)
    obtain ⟨rfl, T, w⟩ := (R.next (by decide) hq).2 n c' t
    have lo : 1254 ≤ q := h.elim (·.since) (by omega)
    have play := T.entry.ram.mem.base.2.1
    have x' : X (q + 1) c' := A.next (h.elim (fun h => by obtain ⟨_, _, _, _, _, p⟩ := h.moves; exact F.along p) (·.2.2.2))
      (by have := R.engine; unfold Gone Leaves; rintro ((e | e | e) | e) <;> rw [e] at this <;> exact absurd this (by decide)) t
    have go (h : Loosed P N E M (q + 1) c' ∨ (1255 ≤ q + 1 ∧ Halted (q + 1) c' ∧ X (q + 1) c') ∧ (q + 1 ≤ 1283 ∨ Lasts c'.p.ram)) :
        I (q + 1) c' ∨ B' (q + 1) c' ∨ On (q + 1) c' := (ends h).imp id .inl
    rcases w.symm with ⟨_, s⟩ | w
    · exact .inr (.inr (.inr (T.timely.sunk (by omega) s)))
    by_cases e6 : c'.p.ram 0x0E = 6
    · exact .inr (.inr (.inr (T.timely.dead (by omega) e6)))
    rcases h with h | ⟨_, r, h, _⟩
    · obtain ⟨d, d9, m1, m2, m3, p⟩ := h.moves
      rcases R.small (by decide) hq t h.calm.engine h.calm.small with ⟨nh, z⟩ | ⟨e, z⟩
      · by_cases e8 : c'.p.ram 0x0E = 8
        · refine go (.inl ⟨⟨T.timely, e8, z, R.still_small (by decide) hq t h.calm.engine h.calm.small e8⟩, by omega, ?_⟩)
          have small : c.p.ram 0x77F ≤ 0x14 := Phased.small (N := N + d) (E := E) (q := q) ⟨N + d, Nat.le_refl _, m1, m2⟩
          have h5 : c.p.ram 0x0E ≠ 5 := by rw [h.calm.engine]; decide
          have un := h.untouched
          have h100 := h.toTimely.hundred hq
          rcases (Area.clock_phase last_fits h.entry un.timer.toTimed un.task h5 small (tick_of main_spec t) play).2 with a | ⟨a, b⟩ | ⟨_, _, two⟩
          · have l : left c.p.ram ≤ left c'.p.ram + 1 := (Area.clock_runs last_fits h.entry un.timer un.task h5 (tick_of main_spec t) play).2.2.2
            exact ⟨d + 1, by omega, by omega, by rw [a, m2]; rfl, by omega, F.next (by omega) h.toNearing p t e8⟩
          · have l := Area.still_left last_fits h.entry un.timer.toTimed h.idle un.task h.calm.timer small h100 t play a
            exact ⟨d, d9, by omega, by rw [a, m2], by omega, F.stay (by omega) h.toNearing p t b e8⟩
          · rw [h.calm.timer] at two; exact absurd two (by decide)
        · have on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 := by
            simp only [hits, List.mem_cons, List.not_mem_nil, or_false, not_or] at nh w
            rcases w with e | e | e | e | e | e | e | e
            · exact .inl e
            · exact .inr e
            · exact absurd e e6
            · exact absurd e e8
            all_goals simp_all
          obtain ⟨k, hk, o⟩ := F.grab (by omega) h.toNearing d9 p t ⟨T.timely, on, z⟩
          obtain ⟨n, n1, n2, n3, n4⟩ := gripped_from (N := N + d) (k := 0) (w := 8) h.toNearing hq ⟨N + d, by omega, m1, m2, m3⟩ (by decide) t play on
          exact .inr (.inr (.inl ⟨k, o, n, by omega, n2, n3, n4⟩))
      · have z' : (c'.p.ram 0x747).toNat = 255 := by rw [z]; rfl
        exact go (.inr ⟨⟨by omega, ⟨T, e.symm.imp id fun e => ⟨.inl e, by omega⟩⟩, x'⟩, .inr (e.symm.imp id fun e => ⟨.inl e, by omega⟩)⟩)
    · have := h.toRoaming.unripe r
      refine go (.inr ⟨⟨by omega, ⟨T, ?_⟩, x'⟩, .inl (by omega)⟩)
      rcases h.how with e | ⟨e, z⟩
      · exact .inl ((R.dies (by decide) hq t e).resolve_right e6)
      · obtain ⟨e', z'⟩ := R.stays (by decide) hq t e (UInt8.le_iff_toNat_le.2 (by show 201 ≤ _; omega))
        exact .inr ⟨e' ▸ e, by omega⟩
  intro q₀ c₀ h
  rcases ends (.inl h) with h | h
  · exact main q₀ c₀ h
  · exact rest q₀ c₀ h

/-! ## Everyone else -/

/-- Everyone else's class `j` charges behind its start. -/
abbrev OpenBy (j : Nat) : Cls := OpenAt 1278 10000 (39504 + 23 * j)

/-- **From charge 1416 on** the clock alone is enough, whatever he does: 1416 + 355 + 140 = 1911. -/
theorem open_late {U : Nat} : Leg oneOne 1910 (fun q c => 1416 ≤ q ∧ OpenAt 1278 10000 U q c) (Rest X) := by
  refine Leg.of_inv (fun q c => 1416 ≤ q ∧ ClosingOf 10000 Ending q c) (fun q c ⟨hq, h⟩ => ?_) (fun q c hq h => (ending_bides.next hq h.2.ending).1)
    fun q c n c' hq ⟨lo, h⟩ t lt => ?_
  · have k := clock24' h.untouched
    have l := h.clock
    refine ⟨hq, h.entry, h.aligned, h.up, by have m := h.mode; rcases m with e | e | e | e | e <;> rw [e] <;> decide,
      ⟨Area.ending_entry last_fits h.entry h.untouched.timer.toTimed, fun _ => h.untouched.timer.clock, ?_, h.untouched.stage q⟩, fun _ => ⟨h.untouched, l⟩⟩
    unfold Play.left at l; omega
  · obtain rfl : n = 1 := ((ending_bides.next hq h.ending).2 n c' t).1
    rcases ((h.next (by decide) ending_bides (by decide) lt).2 1 c' t).2 with x | p | x
    · exact .inl ⟨by omega, x⟩
    · exact .inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inl p))
    · exact .inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inr x))

/-- **What `open_cost` asks.** From charge 1416 on it asks nothing (`open_late`). -/
structure Costs (B Hold : Nat → Cls) : Prop where
  opens : ∀ {j q c}, B j q c → OpenBy j q c
  next : ∀ {j q c c'}, B j q c → q < 1416 → Tick oneOne c 1 c' → OpenBy (j + 1) (q + 1) c' → B (j + 1) (q + 1) c'
  /-- 124 frames are enough behind any grab. -/
  grab : ∀ {j q c c'}, B j q c → q < 1416 → Tick oneOne c 1 c' → Grasped (q + 1) c' → ∃ k, 2954 ≤ 23 * j + 24 * k ∧ 24 ≤ k ∧ Hold k (q + 1) c'

/-- **From `B` to a node of `Rest`.** `D`: `Hold k` is `k` frames from `Walks`. -/
theorem open_cost (F : Costs B Hold) (D : ∀ k start m, Leg oneOne 1910 (fun q c => start ≤ q ∧ Hold k q c ∧ m ≤ count c.p.ram)
      fun q c => start + k ≤ q ∧ Unit.Walks c ∧ m ≤ count c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (fun q c => ∃ j, B j q c) (Rest X) := by
  let Held : Cls := fun q c => ∃ j k, Clocks 1279 10000 (39527 + 23 * j) q c ∧ 2954 ≤ 23 * j + 24 * k ∧ 24 ≤ k ∧ Hold k q c
  have late : Leg oneOne 1910 (fun q c => 1416 ≤ q ∧ ∃ j, B j q c) (Rest X) := by
    rintro q c ⟨l, j, h⟩
    exact open_late q c ⟨l, F.opens h⟩
  have held : Leg oneOne 1910 Held (Rest X) := by
    rintro q₀ c₀ ⟨j, k, g, hk, k2, o⟩
    have k24 := g.small
    have h1 := g.late
    have h2 := g.clock
    have h3 := g.units
    unfold Play.left at h2 h3
    refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q)
      ((D k q₀ (count c₀.p.ram)).mono (A' := fun q c => q = q₀ ∧ c = c₀) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, o, Nat.le_refl _⟩) fun q c _ h => h.imp ?_ id)
      door_far q₀ c₀ ⟨rfl, rfl⟩
    rintro ⟨h4, d, h5⟩
    simp only [Play.left]
    exact ⟨by omega, d, by omega, by omega⟩
  have main : Leg oneOne 1910 (fun q c => q < 1416 ∧ ∃ j, B j q c) (Rest X) := by
    refine Leg.comp (B := fun q c => Held q c ∨ 1416 ≤ q ∧ ∃ j, B j q c) (E := Rest X)
      (Leg.of_inv (fun q c => q < 1416 ∧ ∃ j, B j q c) (fun _ _ h => h) (fun q c hq ⟨_, j, h⟩ => ((F.opens h).next (by omega)).1) fun q c n c' hq ⟨early, j, h⟩ t _ => ?_) (held.or late)
    have o := F.opens h
    have late := o.late
    obtain ⟨rfl, C, w⟩ := (o.next (by omega)).2 n c' t
    have C := C.weaken (a' := 1279) (U' := 39527 + 23 * j) (by omega) (by omega)
    rcases w with m | on | e6 | s
    · have b := F.next h early t ⟨C.weaken (by omega) (by omega), m⟩
      by_cases l : q + 1 < 1416
      · exact .inl ⟨l, j + 1, b⟩
      · exact .inr (.inl (.inr ⟨by omega, j + 1, b⟩))
    · obtain ⟨k, k1, k2, o⟩ := F.grab h early t ⟨C.weaken (Nat.le_refl _) (by omega), on⟩
      exact .inr (.inl (.inl ⟨j, k, C, k1, k2, o⟩))
    · exact .inr (.inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inl ⟨C.entry, C.aligned, e6, C.up⟩)))
    · exact .inr (.inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inr ⟨s, C.untouched, C.clock⟩)))
  intro q₀ c₀ h
  by_cases l : q₀ < 1416
  · exact main q₀ c₀ ⟨l, h⟩
  · exact late q₀ c₀ ⟨by omega, h⟩

#print axioms free_leg
#print axioms open_cost
end Smb.Level.Surface.Wide

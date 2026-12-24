import Smb.Bound.SweepRoomLeg
import Smb.Bound.SweepClock
import Smb.Bound.SweepStand0
import Smb.Bound.SweepStand1
import Smb.Bound.SweepStand2
import Smb.Bound.SweepStand3
import Smb.Level.Surface.Walk

/-!
# The first frame of control on the exit pipe

`stand_run`: from `standing`, a handler run is safe and returns into `standing` (the game is paused), or he is at most 16/256 of a pixel further (`Nudged`).
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Surface

/-- The surface with either halfway page, in normal control. -/
def onTop : Area := { walk with G := paint (paint walk.G halfway) [(0x0E, .set [8])], ext := #[], ev := [3] }

theorem top_hear : hearOk onTop frameHints = true := by native_decide

section
attribute [local irreducible] paint halfway Area.ofText Smb.Level.Surface.walkText
theorem top_door : standDoor = ⟨onTop.G, onTop.rels, onTop.world, onTop.level⟩ := by
  unfold standDoor surfaceDoor
  rw [door_area]
  rfl
end

theorem passes_and {cfg : Scan} {fuel : Nat} {s : Node} {p q : Mark → Bool} (h : passes cfg fuel s p = true) (h' : passes cfg fuel s q = true) :
    passes cfg fuel s (fun m => p m && q m) = true := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true] at *
  exact ⟨h.1, fun m hm => ⟨h.2 m hm, h'.2 m hm⟩⟩

theorem partsAt_fit {a : UInt16} {n : Node} {p : Plain} (h : Fits n p) : ∃ x ∈ partsAt a n, Fits x p := by
  unfold partsAt
  have m := h.glob a
  split
  · exact ⟨n, List.mem_singleton.2 rfl, h⟩
  · rename_i l e
    rw [e] at m
    have mem : p.ram a ∈ l := by simpa [VS.mem] using m
    refine ⟨_, List.mem_map.2 ⟨_, mem, rfl⟩, h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, by simp [Node.view], fun b => ?_, by simp⟩
    refine paint_mem (fun t ht => ?_) fun _ => h.glob b
    simp only [List.mem_singleton, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp [VS.mem]

/-- The pieces behind the test of the pause. -/
theorem fromPause_reach {n : Node} (ok : fromPause n = true) {e : Plan.Core} (code : Code cart e.p) (off : e.ctrl &&& 0x80 = 0) (f : Fits n e.p)
    (q : pipeSpec.out e.p.ram = false) : Reach e fun d => Code cart d.p ∧ ∃ u, tailOk u = true ∧ Fits u d.p := by
  unfold fromPause at ok
  split at ok
  · intro δ _ t he k _
    subst he
    exact .inr ⟨0, Nat.zero_le _, ⟨fun j hj => by obtain rfl := Nat.le_zero.1 hj; exact f.bad, fun j hj => by obtain rfl := Nat.le_zero.1 hj; exact q,
       fun j hj => absurd hj (Nat.not_lt_zero j)⟩, code, n, ok, f⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at ok
    obtain ⟨⟨done, cut⟩, tails⟩ := ok
    refine (Reach.sweep (ord := headOrd) (stop := 0xAEF6) (fuel := 1000000) (s := n)
      (post := fun m => quiet m.node.g && (merged (run (upto headOrd 0xAEF6) 1000000 n).ends).any (m.node.sub ·)) ?_ (fun m h => ?_) code off f).mono ?_
    · simp only [passes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]; exact ⟨done, cut⟩
    · simp only [Bool.and_eq_true] at h; exact h.1
    · rintro d ⟨code', _, m, _, h, f'⟩
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨_, x, hx, sub⟩ := h
      obtain ⟨y, hy, f''⟩ := partsAt_fit (a := 0x33) (f'.mono sub)
      exact ⟨code', y, tails x hx y hy, f''⟩

/-- At most 16/256 of a pixel past pixel 2616, and the frame counter has gone on. -/
structure Nudged (r : Ram) : Prop where
  counter : r 9 = 0x79
  screen : r 0x71A = 0x0A ∧ r 0x71C = 0
  place : r 0x6D = 0x0A ∧ (r 0x86 = 0x36 ∨ r 0x86 = 0x37 ∨ r 0x86 = 0x38 ∧ (r 0x400 = 0 ∨ r 0x400 = 0x10))

theorem edged_sound {n : Node} (h : edged n = true) {p : Plain} (f : Fits n p) : Nudged p.ram := by
  simp only [edged, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have g {a : UInt16} {l : List UInt8} (h : (gAt n.g a).sub (.set l) = true) : p.ram a ∈ l := by simpa [VS.mem] using VS.sub_sound h (f.glob a)
  refine ⟨by simpa using g h1, ⟨by simpa using g h3, by simpa using g h4⟩, by simpa using g h2, ?_⟩
  rcases h5 with h | ⟨h, h'⟩
  · have := g h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact this.imp_right .inl
  · exact .inr (.inr ⟨by simpa using g h, by simpa using g h'⟩)

/-- **One handler run.** -/
theorem stand_run {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits standing c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Code cart d.p ∧ Aligned d ∧ (Fits standing d.p ∨ Nudged d.p.ram) := by
  have k0 := stand0
  have k1 := stand1
  have k2 := stand2
  have k3 := stand3
  simp only [standOk, Bool.and_eq_true] at k0 k1 k2 k3
  obtain ⟨⟨ent, still⟩, k0⟩ := k0
  have run := in_pieces (R := fun m => stands m = true) (U := fun u => tailOk u = true)
    (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, hm, _, code', fit', al'⟩ := run.2 n d t
    refine ⟨code', al', ?_⟩
    simp only [stands, inside, Bool.or_eq_true, Bool.and_eq_true] at hm
    exact hm.imp (fun h => fit'.mono h.2) (edged_sound · fit')
  refine (Reach.sweep (passes_and (passes_and k0 k1.2) (passes_and k2.2 k3.2)) (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  rintro e ⟨code', off, m, _, h, f⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, door⟩, j0⟩, _, j1⟩, ⟨_, j2⟩, _, j3⟩ := h
  rw [top_door] at door
  obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
  refine (hear top_hear rfl rfl h1 h2 h3 h4 h5).bind fun x hx => ?_
  have fx := hx.fits size f.glob
  have hg : standDoor.g = onTop.G := by rw [top_door]
  rw [← hg] at fx
  refine (Reach.sweep (passes_and (passes_and j0 j1) (passes_and j2 j3)) (fun m h => ?_) hx.here.code hx.here.nmiOff fx).bind ?_
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  rintro y ⟨code'', off', m', _, h, f'⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨still', vals⟩, i0⟩, _, i1⟩, ⟨_, i2⟩, _, i3⟩ := h
  have v : y.p.ram 0x776 ∈ ([0, 1, 0x80, 0x81] : List UInt8) := by simpa [VS.mem] using VS.sub_sound vals (f'.glob 0x776)
  have painted (v : UInt8) (e : y.p.ram 0x776 = v) : Fits ⟨m'.node.reg, paint m'.node.g [(0x776, .set [v])]⟩ y.p :=
    f'.painted _ fun a t ht => by
      simp only [List.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      simp [VS.mem, e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at v
  rcases v with v | v | v | v
  · exact fromPause_reach i0 code'' off' (painted _ v) (f'.quiet still')
  · exact fromPause_reach i1 code'' off' (painted _ v) (f'.quiet still')
  · exact fromPause_reach i2 code'' off' (painted _ v) (f'.quiet still')
  · exact fromPause_reach i3 code'' off' (painted _ v) (f'.quiet still')

#print axioms stand_run
end Smb.Bound.Sweep

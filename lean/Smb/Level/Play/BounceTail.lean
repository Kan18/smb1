import Smb.Level.Play.BounceTurns
import Smb.Level.Play.BounceRuns
import Smb.Level.Play.BounceLoads
import Smb.Level.Play.Shrink

/-!
# The struck blocks over the second half of a frame

`tail_blocks`: from `$AEF6` to the end of a frame's body, in `passing`, with `$746` = 0, no fireworks and 100 or more on the timer. Each struck block has one run less to go; a missing tile is put
back if the first picture buffer was empty at `$AEF6` and the frame is not `Loud`; and the wait for that buffer gets shorter with every task of the level loader (`Tail`). `Tail.turn` makes the
`Turn` of a whole frame of it, for a first half that leaves the blocks alone. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle Smb.Level.Play.Shrink

/-- From the state at `$AEF6` to the end of the frame. -/
structure Tail (r r' : Ram) : Prop where
  life : ∀ k n, Life k n r → Life k (n - 1) r'
  turn : ∀ k, Bouncing k r' → Bouncing k r
  flag : ∀ k, r' (nth 0x3EC k) ≠ 0 → Pending k r
  served : ¬ Loud r r' → r 0x300 = 0 → r 0x301 = 0 → (∀ k, r (nth 0x3EC k) = 0) ∨ ∃ k, r (nth 0x3EC k) ≠ 0 ∧ (r' (nth 0x3EC k) = 0 ∨ Bouncing k r)
  wait : r 0x773 = 0 → wait r' < waitOf (r 0x71F)

theorem waitOf_pos (t : UInt8) : 0 < waitOf t := by
  have h : ((List.range 256).all fun t => decide (0 < waitOf t.toUInt8)) = true := by native_decide
  simpa using List.all_eq_true.1 h t.toNat (List.mem_range.2 t.toNat_lt)

/-- **A whole frame**: from `r` to `a` at `$AEF6` nothing is struck and the buffers are as the interrupt left them. -/
theorem Tail.turn_of {r a r' : Ram} (t : Tail a r') (e : ∀ k, ∀ i ∈ slotL, a (nth i k) = r (nth i k)) (task : a 0x71F = r 0x71F) (sel : a 0x773 = 0)
    (free : r 0x773 ≠ 6 → a 0x300 = 0 ∧ a 0x301 = 0) : Turn (¬ Loud a r') r r' := by
  have b (k : Two) : Bouncing k a ↔ Bouncing k r := by unfold Bouncing; rw [e k 0x26 (by simp [slotL])]
  have f (k : Two) := e k 0x3EC (by simp [slotL])
  refine ⟨fun k n l => t.life k n (l.congr fun i hi => e k i (by revert i; decide)), fun k h => (b k).1 (t.turn k h), fun k h => ?_, fun q w => ?_, fun _ w => ?_⟩
  · have := t.flag k h; unfold Pending at this ⊢; rw [b, f] at this; exact this
  · have n6 : r 0x773 ≠ 6 := fun h => by unfold Bounce.wait at w; rw [ite_eq_left h] at w; have := waitOf_pos (r 0x71F); omega
    rcases t.served q (free n6).1 (free n6).2 with h | ⟨k, h, h'⟩
    · exact .inl fun k => (f k).symm.trans (h k)
    · exact .inr ⟨k, by rw [← f]; exact h, h'.imp id (b k).1⟩
  · have := t.wait sel
    unfold Bounce.wait at w ⊢
    split at w
    · rename_i h; rw [ite_eq_left h, ← task]; exact this
    · omega

/-! ## The other pieces -/

/-- In front of the last `rts`: the second buffer is empty or on its way (`d`). -/
def endC (d : UInt16 × VS) : Cells := [Idle.early, (0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), d]
def endBox (d : UInt16 × VS) : Box := { extEntry 0xAF92 0xF9 with cells := sorted (endC d) }
def restM : Follow := { held := 0x747 :: (keptL ++ foeSlots.map numT) }
/-- The game timer's stations, as in `Shrink.restJs`. -/
structure RestOk : Prop where
  look : ∃ h, passing.tripOk h (some (0xAF19, [slotBox 0xAF19 .top []])) none quietM [] [slotBox 0xAF10 .top []] [] = true
  rest : ∃ h, passing.tripOk h (some (0xAF6F, [slotBox 0xAF6F .top []])) none restM (cuts2 (restJs restM)) [slotBox 0xAF29 .top [Idle.hundreds]] [] = true
  last : ∀ d ∈ ([(0x340, .set [0]), (0x773, .set [6])] : Cells), ∃ h, passing.tripOk h none none restM [] [endBox d] [] = true

theorem hold_through {m : Follow} {P : Ram → Prop} {js : List (Station passing)} (hj : ∀ j ∈ js, j.2.2 = m ∧ ∀ x y, j.2.1.eff x y → P x → P y) (h : ∀ x y, m.Still x y → P x → P y)
    {g e : Bool} {r r' : Ram} (t : Trip g e m (effs2 js) r r') (p : P r) : P r' :=
  Trip.run (Q := P) (fun _ s => h _ _ s p) (fun s hs x y z q ef k => by
    obtain ⟨j, hj', rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, b⟩ := hj j hj'
    have k : j.2.2.Still y z := k
    rw [a] at k; exact h _ _ k (b x y ef q)) t

/-- The end of the frame's body, from a box in front of it. -/
theorem goLast {hints : String} {m : Follow} {b : Box} (ok : passing.tripOk hints none none m [] [b] [] = true) {c : Plan.Core} (f : passing.Fit b c) :
    Thru passing.spec [] c (passing.Ran m.Still c.p.ram) := by
  refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) [] _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f True.intro)).mono fun c' T => ?_
  cases T with
  | done a b d e s t => exact ⟨a, b, d, e, s, t.2⟩
  | fit l e => cases e

/-- What the cells of the blocks have to do with the cells other pieces write. -/
def outside (w : List (UInt16 × UInt16)) (l : List UInt16) : Bool := l.all fun a => decide (a < 0x800) && !inRanges w a
theorem outside_eq {w : List (UInt16 × UInt16)} {l : List UInt16} (h : outside w l = true) {s : UInt8} {pc : UInt16} {r : Ram} {c : Plan.Core} (a : passing.Across pc s w r c) :
    ∀ i ∈ l, c.p.ram i = r i := fun i hi => by
  have := List.all_eq_true.1 h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact a.same i this.1 this.2
/-- The numbers' times: behind the enemies nothing changes them. -/
def timesL : List UInt16 := foeSlots.map numT
/-- A slot's cells but the flag. -/
def lifeL : List UInt16 := [0x26, 0xA8, 0xBE, 0xD7, 0x43C]
def sideL : List UInt16 := [0x71F, 0x773, 0x746, 0x7F8, 0x747, 0x1FA, 0x1FB, 0x1FC, 0x340] ++ timesL
theorem put_life : outside putW (([0, 1] : List Two).flatMap fun k => lifeL.map (nth · k)) = true := by decide
theorem put_side : outside putW (sideL ++ saved) = true := by decide
theorem load_times : outside loadW timesL = true := by decide
theorem run_side : (([0, 1] : List Two).all fun k => outside (runW k) (sideL ++ saved)) = true := by decide
theorem run0_other : outside (runW 0) (slotL.map (nth · 1)) = true := by decide
theorem run1_other : outside (runW 1) (slotL.map (nth · 0)) = true := by decide
theorem load_out : outside loadW (0x747 :: 0x746 :: 0x1FA :: 0x1FB :: 0x1FC :: blocksL ++ saved) = true := by decide

theorem stand_side : ∀ d ∈ standC, d.1 ∈ sideL := by decide
theorem Stand.through {pc pc' : UInt16} {x x' : VS} {w : List (UInt16 × UInt16)} {c c' : Plan.Core} (h : Stand pc x c) (a : passing.Across pc' 0xF9 w c.p.ram c')
    (hx : x'.mem c'.p.regs.x = true) (e : ∀ i ∈ sideL, c'.p.ram i = c.p.ram i) : Stand pc' x' c' :=
  ⟨a.here, a.flags, a.mem, hx, fun d hd => by rw [e _ (stand_side d hd)]; exact h.body d hd⟩

/-- Both blocks' runs, the second slot first. -/
theorem runs_both {c : Plan.Core} (h : Stand 0xAF1C .top c) (l : ∀ k, Life k maxRuns c.p.ram) :
    Thru passing.spec [] c fun c' => Stand 0xAF29 .top c' ∧ (∀ i ∈ sideL ++ saved, c'.p.ram i = c.p.ram i) ∧ (∀ k n, Life k n c.p.ram → Life k (n - 1) c'.p.ram) ∧
      (∀ k, Bouncing k c'.p.ram → Bouncing k c.p.ram) ∧ ∀ k, c'.p.ram (nth 0x3EC k) = c.p.ram (nth 0x3EC k) ∨ Bouncing k c.p.ram := by
  refine (Thru.drop (Area.block_run passing_runs (k := 1) (n := maxRuns) h.here h.flags rfl (fun e => absurd e (by decide)) h.mem (l 1))).bind fun c1 ⟨a1, x1, r1⟩ => ?_
  have s1 := outside_eq (List.all_eq_true.1 run_side 1 (two_mem 1)) a1
  have o1 : ∀ i ∈ slotL, c1.p.ram (nth i 0) = c.p.ram (nth i 0) := fun i hi => outside_eq run1_other a1 _ (List.mem_map.2 ⟨i, hi, rfl⟩)
  have h1 : Stand 0xAF26 (.set [0]) c1 := h.through a1 x1 fun i hi => s1 i (List.mem_append_left _ hi)
  have l0 (n : Nat) (l : Life 0 n c.p.ram) : Life 0 n c1.p.ram := l.congr fun i hi => o1 i (by revert i; decide)
  refine (Thru.drop (Area.block_run passing_runs (k := 0) (n := maxRuns) h1.here h1.flags h1.x (fun _ => r1.next) h1.mem (l0 _ (l 0)))).mono fun c2 ⟨a2, _, r2⟩ => ?_
  have s2 := outside_eq (List.all_eq_true.1 run_side 0 (two_mem 0)) a2
  have o2 : ∀ i ∈ slotL, c2.p.ram (nth i 1) = c1.p.ram (nth i 1) := fun i hi => outside_eq run0_other a2 _ (List.mem_map.2 ⟨i, hi, rfl⟩)
  have b0 : Bouncing 0 c1.p.ram ↔ Bouncing 0 c.p.ram := by unfold Bouncing; rw [o1 0x26 (by simp [slotL])]
  have b1 : Bouncing 1 c2.p.ram ↔ Bouncing 1 c1.p.ram := by unfold Bouncing; rw [o2 0x26 (by simp [slotL])]
  refine ⟨h1.through a2 rfl fun i hi => s2 i (List.mem_append_left _ hi), fun i hi => (s2 i hi).trans (s1 i hi), both (fun n l => r2.life n (l0 n l)) (fun n l => ?_),
    both (fun b => b0.1 (r2.turn b)) (fun b => r1.turn (b1.1 b)), both ?_ ?_⟩
  · exact (r1.life n l).congr fun i hi => o2 i (by revert i; decide)
  · exact r2.flag.imp (fun e => e.trans (o1 0x3EC (by simp [slotL]))) b0.1
  · exact r1.flag.imp (fun e => (o2 0x3EC (by simp [slotL])).trans e) id

/-- What the game timer leaves alone, too. -/
def movedL : List UInt16 := 0x747 :: (blocksL ++ ([0x71F, 0x773, 0x746] ++ timesL))
theorem moved_kept : ∀ i ∈ movedL, i ∈ 0x747 :: (keptL ++ timesL) := by decide

/-- **The second half of a frame.** -/
theorem tail_blocks (F : FoesOk) (R : RestOk) {c : Plan.Core} (h : Stand 0xAEF6 .top c) (cool : Cool 0 c.p.ram) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true)
    (l : ∀ k, Life k maxRuns c.p.ram) : Thru passing.spec [] c (passing.Ran Tail c.p.ram) := by
  obtain ⟨_, look⟩ := R.look
  obtain ⟨_, rest⟩ := R.rest
  -- the enemies
  refine (foes_pass F h cool).bind fun ca ⟨ha, sa, pa⟩ => ?_
  -- he is drawn
  refine (go (js := []) look (by simp [effs2]) (by simp) (ha.fit (l := []) (by simp))).bind fun cb ⟨⟨y, hy, f⟩, sb, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨hb, _⟩ := Stand.of_fit (by native_decide) f
  have pb : Passed 6 c.p.ram cb.p.ram := pa.quiet t.2
  -- the updater
  obtain ⟨_, hput⟩ : ∃ h, passing.putsOk h = true := ⟨_, passing_puts⟩
  refine (Thru.drop (Area.put_back passing_bouncy hput hb.here hb.flags hb.mem)).bind fun cc ⟨ac, put⟩ => ?_
  have sc := outside_eq put_side ac
  have hc : Stand 0xAF1C .top cc := hb.through ac rfl fun i hi => sc i (List.mem_append_left _ hi)
  have ec (k : Two) (i : UInt16) (hi : i ∈ lifeL) : cc.p.ram (nth i k) = c.p.ram (nth i k) :=
    (outside_eq put_life ac _ (List.mem_flatMap.2 ⟨k, two_mem k, List.mem_map.2 ⟨i, hi, rfl⟩⟩)).trans (pb.keep _ (List.mem_append_left _ (blocks_mem (by revert i; decide))))
  have lc (k : Two) (n : Nat) (l : Life k n c.p.ram) : Life k n cc.p.ram := l.congr fun i hi => ec k i hi
  have bc (k : Two) : Bouncing k cc.p.ram ↔ Bouncing k c.p.ram := by unfold Bouncing; rw [ec k 0x26 (by simp [lifeL])]
  have fb (k : Two) : cb.p.ram (nth 0x3EC k) = c.p.ram (nth 0x3EC k) := pb.keep _ (List.mem_append_left _ (blocks_mem (by simp [slotL])))
  -- the blocks
  refine (runs_both hc fun k => lc k _ (l k)).bind fun cd ⟨hd, sd, ld, td, fd⟩ => ?_
  have side (i : UInt16) (hi : i ∈ ([0x71F, 0x773, 0x746, 0x7F8] : List UInt16)) : cd.p.ram i = c.p.ram i :=
    ((sd i (List.mem_append_left _ (by revert i; decide))).trans (sc i (List.mem_append_left _ (by revert i; decide)))).trans (pb.keep i (List.mem_append_right _ hi))
  -- the rest, up to the loader
  refine (go (js := restJs restM) rest (by simp [effs2, restJs]) Shrink.rest_free (hd.fit (l := [Idle.hundreds]) fun d hd' => by
    rw [List.mem_singleton.1 hd']; show hundreds.2.mem (cd.p.ram 0x7F8) = true; rw [side 0x7F8 (by simp)]; exact h1)).bind fun ce ⟨⟨y, hy, f⟩, se, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨he, _⟩ := Stand.of_fit (by native_decide) f
  have ke : ∀ i ∈ movedL, ce.p.ram i = cd.p.ram i := by
    refine hold_through (P := fun r => ∀ i ∈ movedL, r i = cd.p.ram i) (fun j hj => ⟨?_, fun x y ef p i hi => ?_⟩) (fun x y s p i hi => (s.1 i (moved_kept i hi)).trans (p i hi)) t fun _ _ => rfl
    · simp only [restJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> rfl
    · have out : ∀ i ∈ movedL, (i < 0x800 ∧ i ≠ 0x787) ∧ inRanges (digitWrites 0xF7) i = false := by decide
      simp only [restJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · rw [congrFun (show y = x from ef) i]; exact p i hi
      · obtain ⟨m, e, k⟩ := ef
        exact ((k.same _ (out i hi).1.1 (out i hi).2).trans (e.2.2 _ (out i hi).1.1 (out i hi).1.2)).trans (p i hi)
      · rw [congrFun (show y = x from ef) i]; exact p i hi
  -- the loader
  have e340 : ce.p.ram 0x340 = 0 := one_mem.1 (he.body (0x340, .set [0]) (by simp [standC, bodyC]))
  refine (Thru.drop (Area.load_step passing_loads he.here he.flags he.mem e340)).bind fun cf ⟨af, two, w⟩ => ?_
  have sf := outside_eq load_out af
  obtain ⟨d2, hd2, m2⟩ : ∃ d ∈ ([(0x340, .set [0]), (0x773, .set [6])] : Cells), d.2.mem (cf.p.ram d.1) = true :=
    two.elim (fun e => ⟨_, List.mem_cons_self, one_mem.2 e⟩) fun e => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, one_mem.2 e⟩
  obtain ⟨_, last⟩ := R.last d2 hd2
  have f7 : passing.Fit (endBox d2) cf :=
    ⟨af.here.code, af.here.nmiOff, ⟨af.here.pc, af.here.sp, rfl, rfl, rfl, flags_mem _ af.flags, af.here.i, af.here.bad, fun d hd => by
      have hd := mem_sorted hd
      have out : ∀ d ∈ ([Idle.early, (0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15])] : Cells),
        d ∈ standC ∧ d.1 ∈ 0x747 :: 0x746 :: 0x1FA :: 0x1FB :: 0x1FC :: blocksL ++ saved := by
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by simp [standC, bodyC], by simp [Idle.early]⟩
      rcases List.mem_append.1 (show d ∈ [Idle.early, (0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15])] ++ [d2] from hd) with hd | hd
      · rw [sf _ (out d hd).2]; exact he.body d (out d hd).1
      · rw [List.mem_singleton.1 hd]; exact m2, af.mem.glob, fun _ _ => rfl⟩, af.mem⟩
  -- the end
  refine (goLast last f7).mono fun c' E => ?_
  have k0 : ∀ i ∈ 0x747 :: (keptL ++ timesL), c'.p.ram i = cf.p.ram i := E.rel.1
  have k' : ∀ i ∈ 0x747 :: keptL, c'.p.ram i = cf.p.ram i := fun i hi => k0 i ((List.mem_cons.1 hi).elim (fun e => List.mem_cons.2 (.inl e)) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have tm (j : Foe) : c'.p.ram (numT j) = cb.p.ram (numT j) := by
    have m : numT j ∈ timesL := List.mem_map.2 ⟨j, mem_foeSlots j, rfl⟩
    have s : numT j ∈ sideL := List.mem_append_right _ m
    exact (k0 _ (List.mem_cons_of_mem _ (List.mem_append_right _ m))).trans ((outside_eq load_times af _ m).trans ((ke _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ m)))).trans
      ((sd _ (List.mem_append_left _ s)).trans (sc _ (List.mem_append_left _ s)))))
  have blk (k : Two) (i : UInt16) (hi : i ∈ slotL) : c'.p.ram (nth i k) = cd.p.ram (nth i k) := by
    have m := blocks_mem (k := k) hi
    exact ((k' _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))).trans (sf _ (by simp [m]))).trans (ke _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have b' (k : Two) : Bouncing k c'.p.ram ↔ Bouncing k cd.p.ram := by unfold Bouncing; rw [blk k 0x26 (by simp [slotL])]
  have e7 : c'.p.ram 0x747 = cb.p.ram 0x747 := (k' _ List.mem_cons_self).trans ((sf _ List.mem_cons_self).trans ((ke _ List.mem_cons_self).trans
    ((sd _ (by decide)).trans (sc _ (by decide)))))
  have sv : ∀ a ∈ saved, c'.p.ram a = c.p.ram a := fun a ha => (E.same a ha).trans ((sf a (List.mem_append_right _ ha)).trans ((se a ha).trans ((sd a (List.mem_append_right _ ha)).trans
    ((sc a (List.mem_append_right _ ha)).trans ((sb a ha).trans (sa a ha))))))
  refine ⟨E.here, E.flags, E.mem, E.two, sv, ⟨fun k n l => (ld k n (lc k n l)).congr fun i hi => blk k i (by revert i; decide), fun k b => (bc k).1 (td k ((b' k).1 b)), fun k n => ?_, fun q e0 e1 => ?_, fun z => ?_⟩⟩
  · rw [blk k 0x3EC (by simp [slotL])] at n
    rcases fd k with e | e
    · rcases put.less k with z | z
      · rw [e] at n; exact absurd z n
      · exact .inr (by rw [← fb k, ← z, ← e]; exact n)
    · exact .inl ((bc k).1 e)
  · have q' : ¬ Loud c.p.ram cb.p.ram := fun x => q (x.imp (fun ⟨j, a, n⟩ => ⟨j, a, by rw [tm j]; exact n⟩) fun x => e7.trans x)
    have eb := pb.buf.resolve_right q'
    rcases put.one (eb.1.trans e0) (eb.2.trans e1) with ⟨z0, z1⟩ | ⟨k, n, z⟩
    · exact .inl (both ((fb 0).symm.trans z0) ((fb 1).symm.trans z1))
    · refine .inr ⟨k, by rw [← fb k]; exact n, ?_⟩
      rcases fd k with e | e
      · exact .inl ((blk k 0x3EC (by simp [slotL])).trans (e.trans z))
      · exact .inr ((bc k).1 e)
  · have w := w ((ke _ (by decide)).trans ((side _ (by simp)).trans z))
    rw [(ke _ (by decide)).trans (side 0x71F (by simp))] at w
    have ew : wait c'.p.ram = wait cf.p.ram := by unfold wait; rw [k' _ (by decide), k' 0x71F (by decide)]
    rw [ew]; exact w

#print axioms tail_blocks
end Smb.Level.Play.Bounce

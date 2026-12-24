import Smb.Bound.SweepRoomPhase
import Smb.Bound.SweepRoomPhaseFirst
import Smb.Bound.SweepRoomPhase0
import Smb.Bound.SweepRoomPhase1
import Smb.Bound.SweepRoomPhase2
import Smb.Bound.SweepRoomPhase3
import Smb.Bound.SweepRoomKeepLeg

/-!
# `$77F` in a handler run of the load of the bonus room

`move_run`: a run from a mask is one charge, and it moves `$77F` and ends in a mask of rank one less at least, or it leaves `$77F` and
ends in a mask of the same rank at least. The ranks are those of `phaseRows`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Level Smb.Level.Pipe Smb.Level.Play

theorem holding_77F {free : Node → Bool} (h : ∀ n, free n = true → leaves77F n = true) (u : UInt8) : Holding free fun r => r 0x77F = u := by
  intro _ _ t n hc hs k J
  exact (writes_step hc hs (h n k) 0x77F (by decide)).trans J

/-! ## Behind the timers -/

/-- The end `r'` of a run that began with `$77F = u`. -/
def Turned (W S : Ram → Prop) (u : UInt8) (r' : Ram) : Prop := (r' 0x77F = phaseDown u ∧ W r') ∨ (r' 0x77F = u ∧ S r')

/-- `$77F` is dealt with, and a sweep to the tail passes from here. -/
def PastLoop (free : Node → Bool) (went stay : Mark → Bool) (u : UInt8) (e : Plan.Core) : Prop :=
  Code cart e.p ∧ ∃ (ord : Order) (m : Mark), passes (keeping ord free) 60000 m.node
      (fun e => back e && if m.node.reg.pc == 0x810E then went e else stay e) = true ∧ Fits m.node e.p ∧
    e.p.ram 0x77F = if m.node.reg.pc == 0x810E then phaseDown u else u

theorem PastLoop.ends {free : Node → Bool} {went stay : Mark → Bool} {u : UInt8} {e : Plan.Core} {W S : Ram → Prop} (h : PastLoop free went stay u e)
    (hf : ∀ n, free n = true → leaves77F n = true) (hw : ∀ (m : Mark) (r : Plain), went m = true → Fits m.node r → W r.ram)
    (hs : ∀ (m : Mark) (r : Plain), stay m = true → Fits m.node r → S r.ram) : Ends (Turned W S u) e := by
  obtain ⟨code, ord, m, ok, fit, val⟩ := h
  refine ⟨code, ord, free, 60000, m.node, _, (fun r => r 0x77F = if m.node.reg.pc == 0x810E then phaseDown u else u), ok, fun x h => (Bool.and_eq_true_iff.1 h).1, holding_77F hf _, fit, val, fun x r h f J => ?_⟩
  have h := (Bool.and_eq_true_iff.1 h).2
  split at h
  · rename_i e; rw [e] at J; exact .inl ⟨J, hw x r h f⟩
  · rename_i e; rw [if_neg e] at J; exact .inr ⟨J, hs x r h f⟩

theorem PastLoop.once {free : Node → Bool} {went stay : Mark → Bool} {u : UInt8} {e : Plan.Core} {W S : Ram → Prop} (h : PastLoop free went stay u e)
    (hf : ∀ n, free n = true → leaves77F n = true) (hc : ∀ n, free n = true → n.reg.pc ≠ 0x90CC)
    (hw : ∀ (m : Mark) (r : Plain), went m = true → Fits m.node r → W r.ram)
    (hs : ∀ (m : Mark) (r : Plain), stay m = true → Fits m.node r → S r.ram) : Once (Turned W S u) e := by
  obtain ⟨code, ord, m, ok, fit, val⟩ := h
  refine ⟨code, ord, free, 60000, m.node, _, (fun r => r 0x77F = if m.node.reg.pc == 0x810E then phaseDown u else u), ok, fun x h => (Bool.and_eq_true_iff.1 h).1, holding_77F hf _, fit, val, fun x r h f J => ?_, hc⟩
  have h := (Bool.and_eq_true_iff.1 h).2
  split at h
  · rename_i e; rw [e] at J; exact .inl ⟨J, hw x r h f⟩
  · rename_i e; rw [if_neg e] at J; exact .inr ⟨J, hs x r h f⟩

/-! ## The timers -/

section
attribute [local irreducible] paint between
theorem tock_g (l : Cells) (v : UInt8) : (tockNode l v).g = paint (Array.replicate 0x800 VS.top) (l ++ [(0x77F, .set [v])]) := by
  unfold tockNode
  exact between_g _ _ _
end

theorem tock_ok {l : Cells} (hl : l ∈ tockCells77F) {v : UInt8} (hv : v ≤ 0x14) : tockOk l v = true := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 RoomLoad.tocksPhased l hl) v.toNat (List.mem_range.2 (by
    have := UInt8.le_iff_toNat_le.1 hv
    have e : (0x14 : UInt8).toNat = 20 := rfl
    omega))
  rwa [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at k

theorem tocks_go {ord' ord : Order} {free : Node → Bool} {went stay : Mark → Bool} {n : Node} (ok : tocks ord' ord free went stay n = true)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits n c.p) (small : c.p.ram 0x77F ≤ 0x14) :
    Reach c (PastLoop free went stay (c.p.ram 0x77F)) := by
  obtain ⟨door, ok⟩ := Bool.and_eq_true_iff.1 ok
  simp only [tockDoor, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at door
  obtain ⟨⟨⟨pc, sp⟩, pr⟩, l, hl, cells⟩ := door
  have start : Fits (tockNode l (c.p.ram 0x77F)) c.p := by
    refine ⟨fit.pc.trans pc, fit.sp.trans sp, rfl, rfl, rfl, VS.sub_sound pr fit.p, fit.i, fit.bad, by simp [Node.view, tockNode, between], fun a => ?_, by simp⟩
    rw [tock_g]
    refine paint_mem (fun t ht => ?_) fun _ => top_mem a _
    rcases List.mem_append.1 ht with ht | ht
    · exact VS.sub_sound (cells _ ht) (fit.glob a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht)
      simp [VS.mem]
  refine (Reach.pair (J := fun _ => True) ok (fun m h => ?_) (tock_ok hl small) (fun _ _ _ _ _ _ => trivial) code off fit start trivial).mono ?_
  · simp only [Bool.and_eq_true] at h; exact h.1
  rintro e ⟨code', _, _, m, m', h, f, _, h', f'⟩
  have h' := Bool.and_eq_true_iff.1 h'
  refine ⟨code', ord, m, (Bool.and_eq_true_iff.1 h).2, f, ?_⟩
  have k := VS.sub_sound h'.2 (f'.glob 0x77F)
  rw [show m'.node.reg.pc = m.node.reg.pc from f'.pc.symm.trans f.pc] at k
  simpa [VS.mem] using k

theorem phases_go {ord : Order} {free : Node → Bool} {went stay : Mark → Bool} {n : Node} (ok : phases ord free went stay n = true)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits n c.p) {u : UInt8} (hu : c.p.ram 0x77F = u) (small : u ≤ 0x14) :
    Reach c (PastLoop free went stay u) := by
  refine (Reach.halt (J := fun r => r 0x77F = u) ok (fun m h => (Bool.and_eq_true_iff.1 h).1) (holding_77F (fun _ h => h) u) code off fit hu).bind ?_
  rintro e ⟨code', off', J, m, h, f, _⟩
  have := tocks_go (Bool.and_eq_true_iff.1 h).2 code' off' f (by rw [J]; exact small)
  rwa [J] at this

/-! ## A run from a mask -/

/-- The registers at the start of a handler run. -/
structure Like (p : Plain) : Prop where
  pc : p.regs.pc = 0x8082
  sp : p.regs.s = 0xFC
  flags : p.regs.p &&& 0x3C = 0x24
  i : p.regs.p &&& 4 ≠ 0
  bad : p.bad = false

/-- A handler run that starts with the RAM `r` starts in a mask of rank `d - k` or more. -/
def InRank (rows : List Ranked) (d k : Nat) (r : Ram) : Prop := ∀ p : Plain, Like p → p.ram = r → ∃ y ∈ rows, d ≤ y.1 + k ∧ Fits y.2 p

theorem inRank_sound {rows : List Ranked} {d k : Nat} (m : Mark) (r : Plain) (h : inRank rows d k m = true) (f : Fits m.node r) :
    InRank rows d k r.ram := by
  intro p l e
  have fit : Fits (entry m.node.g) p :=
    ⟨l.pc, l.sp, rfl, rfl, rfl, plain_regP l.flags, l.i, l.bad, by simp [Node.view, Smb.Bound.Sweep.entry], fun a => by rw [e]; exact f.glob a, by simp⟩
  obtain ⟨x, hx, fx⟩ := parts_fit fit
  obtain ⟨y, hy, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, inside] at z
  exact ⟨y, hy, z.1, fx.mono z.2.2⟩

theorem row_moves {rows : List Ranked} {r : Ranked} (ok : rowPhases rows r = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits r.2 c.p) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    n = 1 ∧ Turned (fun r' => r.1 ≤ 1 ∨ InRank rows r.1 1 r') (InRank rows r.1 0) (c.p.ram 0x77F) d.p.ram := by
  simp only [rowPhases, Bool.and_eq_true] at ok
  obtain ⟨⟨ent, still⟩, ok⟩ := ok
  have last {e : Plan.Core} (h : PastLoop leavesAll (fun e => decide (r.1 ≤ 1) || inRank rows r.1 1 e) (inRank rows r.1 0) (c.p.ram 0x77F) e) :
      Once (Turned (fun r' => r.1 ≤ 1 ∨ InRank rows r.1 1 r') (InRank rows r.1 0) (c.p.ram 0x77F)) e :=
    h.once (fun n h => (Bool.and_eq_true_iff.1 h).1) (fun n h => by simpa using (Bool.and_eq_true_iff.1 h).2)
      (fun m p h f => by
        rcases Bool.or_eq_true_iff.1 h with h | h
        · exact .inl (of_decide_eq_true h)
        · exact .inr (inRank_sound m p h f)) fun m p h f => inRank_sound m p h f
  refine pieces_once (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) t
  have start := b.fits fit.glob
  have self : d.p.ram 0x77F = c.p.ram 0x77F := by rw [b.ram]
  split at ok
  · refine (Reach.halt (J := fun r => r 0x77F = c.p.ram 0x77F) ok (fun m h => ?_) (holding_77F (fun _ h => h) _) b.here.code b.here.nmiOff start self).bind ?_
    · simp only [Bool.and_eq_true] at h; exact h.1.1
    rintro e ⟨codeE, offE, J, m, h, f, _⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, door⟩, next⟩ := h
    rw [falling_door] at door
    obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears codeE offE door
    refine (hear falling_hear hearing.1 hearing.2 h1 h2 h3 h4 h5).bind fun x H => ?_
    have J' : x.p.ram 0x77F = c.p.ram 0x77F := (H.same 0x77F (by decide) (by decide)).trans J
    exact (phases_go next H.here.code H.here.nmiOff (H.fits size f.glob) J' small).mono fun _ => last
  · exact (phases_go ok b.here.code b.here.nmiOff start self small).mono fun _ => last

/-! ## The masks -/

theorem moves_length : (phaseRows RoomLoad.base).length = 184 := by native_decide

theorem moves_checked : ∀ r ∈ phaseRows RoomLoad.base, rowPhases (phaseRows RoomLoad.base) r = true := by
  have part : ∀ i < 8, phasesPart (phaseRows RoomLoad.base) i = true := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RoomLoad.phased0
    · exact RoomLoad.phased1
    · exact RoomLoad.phased2
    · exact RoomLoad.phased3
    · exact RoomLoad.phased4
    · exact RoomLoad.phased5
    · exact RoomLoad.phased6
    · exact RoomLoad.phased7
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [moves_length] at hi
  refine List.all_eq_true.1 (part (i / 23) (by omega)) _ (List.mem_iff_getElem.2 ⟨i % 23, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop, moves_length]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- The masks are those of `base`. -/
theorem moves_base {r : Ranked} (h : r ∈ phaseRows RoomLoad.base) : ∃ b ∈ RoomLoad.base, b.2 = r.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x.1, (List.of_mem_zip hx).1, rfl⟩

theorem moves_waits {j : Nat} {c : Plan.Core} (h : On (phaseRows RoomLoad.base) j c) : c.p.ram 0x0E = 0 ∨ c.p.ram 0x0E = 7 := by
  obtain ⟨_, _, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, e⟩ := moves_base hr
  have k := base_keeps b hb
  simp only [rowKeeps, Bool.and_eq_true] at k
  exact waits_mem k.1.2 (by rw [e]; exact fit)

/-- In a mask of the load the registers are those of a handler run's start. -/
theorem on_like {v w : UInt8} (hv : v < 2) (hw : w < 3) {j : Nat} {c : Plan.Core} (h : On (fallRows v w) j c) : Like c.p := by
  obtain ⟨code, al, r, hr, _, fit⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  have k := base_keeps b hb
  simp only [rowKeeps, Bool.and_eq_true] at k
  have fit := sized_base hv hw hb fit
  have e := fit.enter k.1.1.1 code al (fit.quiet k.1.1.2)
  exact ⟨e.pc, e.sp, e.flags, e.i, e.bad⟩

theorem InRank.on {d k : Nat} {c : Plan.Core} (h : InRank (phaseRows RoomLoad.base) d k c.p.ram) (code : Code cart c.p) (al : Aligned c) (l : Like c.p) :
    On (phaseRows RoomLoad.base) (d - k) c := by
  obtain ⟨y, hy, le, f⟩ := h c.p l rfl
  exact ⟨code, al, y, hy, by omega, f⟩

/-- **What a handler run from a mask of the load does to `$77F`**, `m` moves before control at least. -/
theorem move_run {m : Nat} {c : Plan.Core} (h : On (phaseRows RoomLoad.base) m c) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {d : Plan.Core}
    (t : Tick pipeSpec c n d) : n = 1 ∧ ∃ i, m ≤ i ∧
      Turned (fun r' => i ≤ 1 ∨ InRank (phaseRows RoomLoad.base) i 1 r') (InRank (phaseRows RoomLoad.base) i 0) (c.p.ram 0x77F) d.p.ram := by
  obtain ⟨code, al, r, hr, le, fit⟩ := h
  obtain ⟨a, b⟩ := row_moves (moves_checked r hr) code al fit small t
  exact ⟨a, r.1, le, b⟩

#print axioms move_run
end Smb.Bound.Sweep

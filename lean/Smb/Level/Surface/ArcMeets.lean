import Smb.Level.Surface.RoverFar
import Smb.Level.Surface.SkyRun

/-!
# Where he can meet a goomba, by the clock

`n` movements after they were loaded both goombas are at most at pixel 2792 + n/2. `Clear n m r`: he is under control and more than 14 pixels to the right of that, with the box of this frame.
Then they leave him alone (`quiet_at`), so a stomp is at most at pixel 2806 + n/2 (`half_meets`). `quiet_ctrl` is this for `n` = 401.

`half_meets` is the enemies' half for the path of `Arch`: a stomp, and where it is, and that it is not above the screen.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Routine.EnemyBox (at16)
open Smb.Level.Surface.Steer
open Smb.Level.Surface.Hits (After hisBut Kept six_any tail_any five_by)
open Smb.Bound.SpeedLink (hc speedOk)

variable {n : Nat} {r s q e : Ram} {c : Plan.Core}

/-- He is under control, right of the goombas, `n` movements after their start. -/
structure Clear (n : Nat) (m : UInt16) (r : Ram) : Prop where
  does : r 0x0E = 8
  stands : Stands r m
  far : 5612 + n ≤ 2 * (at16 (r 0x6D) (r 0x86)).toNat

theorem Clear.same {m : UInt16} {r r' : Ram} (s : ∀ a ∈ keeps, r' a = r a) (g : Clear n m r) : Clear n m r' := by
  have e {a : UInt16} (ha : (keeps.contains a) = true) : r' a = r a := s a (by simpa using ha)
  obtain ⟨g1, ⟨b, sn, w, ri, lv⟩, f⟩ := g
  have ed : edge16 r' = edge16 r := by simp only [edge16]; rw [e (a := 0x71A) (by native_decide), e (a := 0x71C) (by native_decide)]
  refine ⟨(e (by native_decide)).trans g1, ⟨?_, by rw [ed]; exact sn, ?_, ?_, lv⟩, ?_⟩
  · unfold HisBox at b ⊢
    rw [ed, e (a := 0x4AC) (by native_decide), e (a := 0x4AE) (by native_decide)]; exact b
  · rw [e (a := 0x6D) (by native_decide), e (a := 0x86) (by native_decide)]; exact w
  · rw [ed, e (a := 0x71B) (by native_decide), e (a := 0x71D) (by native_decide)]; exact ri
  · rw [e (a := 0x6D) (by native_decide), e (a := 0x86) (by native_decide)]; exact f

theorem quiet_at (hn : n ≤ 5000) (m : UInt16) : Quiet (Clear n m) n where
  stable := Clear.same
  live := by
    intro k hk n' j c hn' h b t l p o g
    have hi := p.high
    have sp : 2 * foeSpot c.p.ram k ≤ 5584 + n := by rw [foeSpot_fine]; omega
    unfold foeSpot at sp
    have f := g.far
    refine (beside hk (n := j) h (b.app t) l (fun e => by subst e; exact o) g.stands ?_ ?_).mono fun c' A =>
      ⟨A.here, A.tl.right, A.cls, fun a ha => A.same a (List.mem_append_right _ ha), A.kept, A.other⟩
    · rw [UInt8.lt_iff_toNat_lt]; show _ < 64; omega
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, at16_nat, show (14 : UInt16).toNat = 14 from rfl]; omega
  dead := by
    intro k hk j c h t l o g
    have hb {k : Foe} {b : Fin 3} (e : (highs b).mem (c.p.ram (Foe.high k)) = true) : Has [(Foe.high k, highs b)] c.p.ram := fun d hd => by
      rw [List.mem_singleton.1 hd]; exact e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high 0))
      refine zero_by (List.all_eq_true.1 ctrl_dead0 b (three b)) (by native_decide) (by native_decide) ?_ h t (((ctrl_has g.does).app (hb e)).app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩
    · obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high 1))
      obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      refine one_by (ps := [offC 1, deadC 1]) (ctrl_dead1 b q) (by native_decide) (by native_decide) ?_ h t (((ctrl_has g.does).app (hb e)).app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩

/-- **Clear of the goombas he is as he was**, or out of control. -/
theorem half_clear (hn : n ≤ 5000) {m : UInt16} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Clear n m c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (Hits.Out c'.p.ram ∨ ∀ a ∈ hisBut, c'.p.ram a = c.p.ram a) := by
  have st := Kept.steady g.does
  refine (five_by (quiet_at hn m) hn (Nat.le_refl _) (Nat.le_refl _) h b H g).bind fun c1 G => ?_
  refine (six_any st ⟨G.toGoes, .inr fun a ha => G.own a (mem_of (by native_decide) ha)⟩).bind fun c2 g2 => ?_
  exact (tail_any st g2).mono fun _ R => ⟨R.here.pc, R.rel.2⟩

private theorem seen_c {p l l0 : UInt16} (w : l0 < 0xFF00) (k : l ≤ l0 + 3) (a : 1 ≤ p - l) (b : p - l ≤ 239) : l ≤ p ∧ p - l ≤ 239 := by bv_decide

/-- `Fit8.right` without its place. -/
theorem clear_of_place (f : Fit7 r) (m : late.Mem r) (h : Same r s) (mv : Steer.Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e)
    (lo : 256 ≤ placeR q) (hi : placeR q < 1048576) (far : 5612 + n ≤ 2 * Push.px e) : ∃ m, Clear n m e := by
  have d := h.dry (mem_dry m).1
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move d.spring
  have k := inside_c (hc s) (Stride.speed s) lock lr (Stride.speed_ok sp) ed wo (h.inside f.inside)
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at k st
  rw [← hm] at k st
  obtain ⟨_, _, k1, k2⟩ := k
  obtain ⟨_, st1, st2, _⟩ := st
  have eP : (hc (moveRam s)).P = at16 (q 0x6D) (q 0x86) := by rw [mv.agree 0x6D (by decide), mv.agree 0x86 (by decide)]; rfl
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have k1 : 1 ≤ at16 (q 0x6D) (q 0x86) - edge16 q := by rw [← eP, ← eL]; exact k1
  have k2 : at16 (q 0x6D) (q 0x86) - edge16 q ≤ 239 := by rw [← eP, ← eL]; exact k2
  rw [eL] at st2
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : 1 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; exact far⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]; exact seen_c wo st2 k1 k2
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

/-- **Behind the enemies' half**, if he is still under control: as at the enemies, or he has stomped one, in time and not from above the screen. -/
inductive Meets (n : Nat) (e r' : Ram) : Prop
  | same (all : ∀ a ∈ Hits.his, r' a = e a)
  | stomp {v : UInt8} (does : Hits.Stomped v e r') (early : 2 * Push.px e < 5612 + n) (seen : e 0xB5 = 0 → 0xE0 ≤ e 0xCE)

theorem half_meets (hn : n ≤ 5000) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0)
    (z7 : c.p.ram 0x747 = 0) (w : Armed c.p.ram) (un : Unseen c.p.ram) (cl : 5612 + n ≤ 2 * Push.px c.p.ram → ∃ m, Clear n m c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => r' 0x0E = 8 → Meets n r r' ∧ Drift r r') c.p.ram) := by
  have one := half_wide hn hn h b H e8 z z7 w
  have no {c' : Plan.Core} {v : UInt8} (hv : v ≠ 0) (S : Hits.Stomped v c.p.ram c'.p.ram) (k : c'.p.ram 0x791 = c.p.ram 0x791) : False :=
    hv (S.count.symm.trans (k.trans S.none))
  have two : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (5612 + n ≤ 2 * Push.px c.p.ram → c'.p.ram 0x0E = 8 → c'.p.ram 0x791 = c.p.ram 0x791) := by
    by_cases k : 5612 + n ≤ 2 * Push.px c.p.ram
    · obtain ⟨m, g⟩ := cl k
      exact (half_clear hn h b H g).mono fun c' ⟨p, o⟩ => ⟨p, fun _ e => o.elim (fun o => absurd e o.ne) fun o => o _ (by native_decide)⟩
    · exact one.mono fun c' R => ⟨R.here.pc, fun a => absurd a k⟩
  have three : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE0 → c'.p.ram 0x791 = c.p.ram 0x791) := by
    by_cases k : c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE0
    · exact (hid_kept h b e8 (un k.1 k.2)).mono fun c' ⟨p, o⟩ => ⟨p, fun _ => o⟩
    · exact one.mono fun c' R => ⟨R.here.pc, fun a => absurd a k⟩
  refine ((one.both two (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).both three (List.mem_singleton.2 rfl) (fun _ R => R.1.here.pc) (fun _ x => x.1)).mono ?_
  rintro c' ⟨⟨R, _, far⟩, _, hid⟩
  refine ⟨R.here, R.flags, R.mem, R.two, R.same, fun e => ?_⟩
  rcases R.rel.2.2 with o | ⟨_, A, D⟩
  · exact absurd e o.ne
  have st {v : UInt8} (hv : v ≠ 0) (S : Hits.Stomped v c.p.ram c'.p.ram) : Meets n c.p.ram c'.p.ram :=
    .stomp S (Nat.lt_of_not_le fun k => no hv S (far k e)) fun z => by
      rcases u8_split (c.p.ram 0xCE) 0xE0 with k | k
      · exact (no hv S (hid ⟨z, k⟩)).elim
      · exact k
  refine ⟨?_, D⟩
  rcases A with o | k | S | ⟨S, _⟩
  · exact absurd e o.ne
  · exact .same k
  · exact st (by decide) S
  · exact st (by decide) S

#print axioms half_meets
end Smb.Level.Surface.Arcs

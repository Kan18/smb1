import Smb.Level.Surface.UnitShort
import Smb.Level.Surface.UnitFree
import Smb.Level.Surface.LateOwnEnd
import Smb.Level.Surface.UnitHoldA
import Smb.Level.Surface.UnitHoldB
import Smb.Level.Surface.UnitHoldC
import Smb.Level.Surface.UnitHoldD
import Smb.Level.Surface.UnitHoldE
import Smb.Level.Surface.FairHead
import Smb.Level.Surface.FairLight

/-!
# Short of the pole he does not hold it at the end of the frame

`short_end`: from `$B15A` at pixel 2672 to 3135 to `$8178`, over the first visit of `$B15D`: `$0E` is neither 4 nor 5 there. This is all it says; what else the frame does comes from
another run, joined at `$8178` (`UnitCross`).
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- One place less to avoid. -/
theorem thru_less {S : Spec} {b : UInt16} {W : List UInt16} {c : Plan.Core} {Q : Plan.Core → Prop} (h : Thru S (b :: W) c Q) : Thru S W c Q :=
  fun δ _ t e k hc => (h δ t e k hc).imp
    (fun ⟨s, a⟩ => ⟨⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, fun m => (s.before j hj).2.2 (List.mem_cons_of_mem _ m)⟩⟩, a⟩)
    fun ⟨m, hm, s, q⟩ => ⟨m, hm, ⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, fun m => (s.before j hj).2.2 (List.mem_cons_of_mem _ m)⟩⟩, q⟩

/-- What the collision's checks are told in front. -/
theorem behind_of {r : Ram} (k : Has stackC r) (s : Has stSteer r) : Has Falling.behindC r := fun d hd => by
  simp only [Falling.behindC, Falling.homeC, bodyC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s _ (by simp [stSteer])
  · exact s _ (by simp [stSteer])
  · exact s _ (by simp [stSteer])
  · exact k _ (by simp [stackC, moveStack])
  · exact k _ (by simp [stackC, moveStack])
  · exact k _ (by simp [stackC, moveStack])
  · exact k _ (by simp [stackC, moveStack])
  · exact k _ (by simp [stackC])
  · exact k _ (by simp [stackC])
  · exact k _ (by simp [stackC])

attribute [local irreducible] late shortW shortR in
set_option maxRecDepth 100000 in
/-- `$0E` and what the rest of the frame needs, behind the first return of the collision. -/
theorem short_back {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (s : Has stSteer c.p.ram)
    (state : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (p : Short c.p.ram) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has ((0x0E, .set [3, 4, 8]) :: (Falling.homeC ++ bodyC)) c'.p.ram ∧ (c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 8) := by
  have bh := behind_of k s
  have pre {pg : UInt8} {x : VS} (e : c.p.ram 0x6D = pg) (m : x.mem (c.p.ram 0x86) = true) : Has (shortPre pg x) c.p.ram := by
    refine Has.sort fun d hd => ?_
    simp only [bodyC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s _ (by simp [stSteer])
    · exact s _ (by simp [stSteer])
    · exact s _ (by simp [stSteer])
    · rcases state with e | e | e <;> simp [VS.mem, e]
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC, moveStack])
    · exact k _ (by simp [stackC])
    · exact k _ (by simp [stackC])
    · exact k _ (by simp [stackC])
    · simp [VS.mem, e]
    · exact m
  have go {pg : UInt8} {a n : Nat} (ok : restOk pg a n = true) (e : c.p.ram 0x6D = pg) (m : (spanX a n).mem (c.p.ram 0x86) = true) :
      Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has ((0x0E, .set [3, 4, 8]) :: (Falling.homeC ++ bodyC)) c'.p.ram ∧ (c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 8) := by
    refine (thru_less (did_at (fam := restFam pg (spanX a n)) ok (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h.here h.flags rfl (pre e m) h.mem)).mono ?_
    rintro c' ⟨A, _, l, hl, post⟩
    obtain rfl : l = restC := List.mem_singleton.1 hl
    have w : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 8 := by simpa [VS.mem] using post (0x0E, .set [3, 8]) (by simp [restC])
    have st : ∀ i ∈ ([0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC] : List UInt16), c'.p.ram i = c.p.ram i :=
      clear_of (w := shortW) A.same (by native_decide)
    refine ⟨⟨A.here, A.flags, A.mem, rfl⟩, fun d hd => ?_, w⟩
    simp only [Falling.homeC, bodyC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases w with w | w <;> simp [VS.mem, w]
    · rw [st _ (by simp)]; exact bh _ (by simp [Falling.behindC, Falling.homeC])
    · rw [st _ (by simp)]; exact bh _ (by simp [Falling.behindC, Falling.homeC])
    · rw [st _ (by simp)]; exact bh _ (by simp [Falling.behindC, bodyC])
    · rw [st _ (by simp)]; exact bh _ (by simp [Falling.behindC, bodyC])
    · rw [st _ (by simp)]; exact bh _ (by simp [Falling.behindC, bodyC])
    · exact post (0x340, .set [0]) (by simp [restC])
    · exact post (0x773, .set [0, 6]) (by simp [restC])
  rcases p.cells with ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩ | ⟨e, m⟩
  · exact go (pg := 0x0A) (a := 0x70) (n := 0x90) restA e m
  · exact go (pg := 0x0B) (a := 0) (n := 0x70) restB e m
  · exact go (pg := 0x0B) (a := 0x70) (n := 0x70) restThird e m
  · exact go (pg := 0x0B) (a := 0xE0) (n := 0x20) restD e m
  · exact go (pg := 0x0C) (a := 0) (n := 0x40) restE e m

/-- **Short of the pole he does not hold it at the end of the frame.** -/
theorem short_end {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (s : Has stSteer c.p.ram)
    (state : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (p : Short c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Off c'.p.ram := by
  refine (short_back h k s state p).bind fun c1 ⟨h1, k1, e1⟩ => ?_
  refine (Falling.body_goes (js := []) (l := bodyC) Falling.glide_ok bodyC_plain (by simp) (by simp) h1 k1).bind fun c2 ⟨h2, k2, _, t⟩ => free_half h2 k2 ?_
  rcases t.2.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl) with g | g
  · unfold Off; rw [g]; rcases e1 with e | e <;> rw [e] <;> rfl
  · have g : c2.p.ram 0x0E = 6 := by simpa [VS.mem] using g
    unfold Off; rw [g]; rfl

#print axioms short_end
end Smb.Level.Surface.Steer

import Smb.Level.Play.EndingTrail

/-!
# Reading the trail of a frame with a star flag

`before k d S` is what holds of the slots, the castle, `$746` and `$0E` while the flag is in slot `k`, `behind d S` what holds when a
power-up has taken its slot. `lead_read` goes to the flag's task, `tail_read` from there to the end of the frame.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def EndKind.busy (d : EndKind) : Cells := if d = .early then [] else [ends]
def before (k : Slot) (d : EndKind) (S : List UInt8) : Cells := others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1]), (0x746, .set S)] ++ d.busy
def behind (d : EndKind) (S : List UInt8) : Cells := allTame ++ castle ++ [(0x746, .set S)] ++ d.busy

theorem alive_eff (d : EndKind) {x y : Ram} (h : d.alive.eff x y) : Did aliveFam x y := by
  cases d <;> first | exact h | exact h.elim id id
theorem power_eff (d : EndKind) {x y : Ram} (h : d.power.eff x y) : Did powerFam x y := by cases d <;> exact h

theorem mem_turns {a b : Nat} {j : Joint passing} (h : j ∈ turnsOf a b) : ∃ i, j = floatJoint i := by
  simp only [turnsOf, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h; exact ⟨i, rfl⟩

def floatsKeep (C : Cells) (H : List UInt16) : Bool := allSlots.all fun j => carriesFam (floatFam j) C C H

theorem turns_keep {C : Cells} {H : List UInt16} (h : floatsKeep C H = true) {a b : Nat} {r0 : Ram} :
    ∀ j ∈ turnsOf a b, ∀ x y, j.eff x y → Has C H r0 x → Has C H r0 y := by
  intro j hj x y e
  obtain ⟨i, rfl⟩ := mem_turns hj
  exact carry_fam (List.all_eq_true.1 h i (List.mem_finRange i)) e

/-! ## Up to the task -/

def leadOk (k : Slot) (d : EndKind) (S : List UInt8) (H : List UInt16) : Bool :=
  (d.mode k).carries (before k d S) H && floatsKeep (before k d S) H && carriesFam aliveFam (before k d S) (before k d S) H

theorem lead_read {k : Slot} {d : EndKind} {S : List UInt8} {H : List UInt16} (h : leadOk k d S H = true) {b r r' : Ram} {fs : Effs}
    (q : Has (before k d S) H b r) (t : Trail (d.mode k) (effsOf ((d.lead k).map (·, d.mode k)) ++ fs) r r') :
    ∃ x, Has (before k d S) H b x ∧ Trail (d.mode k) fs x r' := by
  simp only [leadOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨x, m', e, q', t'⟩ := Trail.pass h1 h1 (fun j hj x y e => by
    simp only [EndKind.lead, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · rw [List.mem_singleton.1 hj] at e; exact carry_fam h3 (alive_eff d e)
      · cases hj
    · exact turns_keep h2 j hj x y e) q t
  rcases e with rfl | rfl <;> exact ⟨x, q', t'⟩

/-! ## From the task to the end -/

def tailOk (k : Slot) (d : EndKind) (m : Follow) (S : List UInt8) (H H' : List UInt16) : Bool :=
  m.carries (before k d S) H && (d.modeB k).carries (before k d S) H && floatsKeep (before k d S) H &&
  carriesFam lateFam (before k d S) (before k d S) H &&
  (k.val != 5 || ((d.modeB k).carries (behind d S) H' && d.gone.carries (behind d S) H' && floatsKeep (behind d S) H' &&
    carriesFam lateFam (behind d S) (behind d S) H' && carriesFam powerFam (before k d S) (behind d S) H' && H'.all H.contains))

theorem tame_star : (tame 5).mem 0x31 = false := by decide

theorem tail_read {k : Slot} {d : EndKind} {m : Follow} {S : List UInt8} {H H' : List UInt16} (h : tailOk k d m S H H' = true) {b r r' : Ram}
    (q : Has (before k d S) H b r)
    (t : Trail m (effsOf ((turnsOf k.val 6).map (·, d.modeB k)) ++ (effsOf ((d.taken k).map (·, d.gone)) ++ [(lateJoint.eff, d.modeB k)])) r r') :
    Has (before k d S) H b r' ∨ Has (behind d S) H' b r' := by
  simp only [tailOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have last {M : Follow} {C : Cells} {H : List UInt16} (c1 : M.carries C H = true) (c2 : (d.modeB k).carries C H = true)
      (c3 : carriesFam lateFam C C H = true) {x : Ram} (q : Has C H b x) (t : Trail M [(lateJoint.eff, d.modeB k)] x r') : Has C H b r' := by
    rcases t with t | ⟨u, v, s, e, s'⟩
    · rw [carries_solo c1] at t; exact carry c1 t q
    · exact carry c2 s' (carry_fam c3 e (carry c1 s q))
  obtain ⟨x, m', hm', q, t⟩ := Trail.pass h1 h2 (turns_keep h3) q t
  have c : m'.carries (before k d S) H = true := by rcases hm' with rfl | rfl <;> assumption
  by_cases k5 : k.val = 5
  · obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h5.resolve_left (fun n => n k5)
    rw [EndKind.taken, if_pos k5] at t
    have star {y : Ram} (q : Has (before k d S) H b y) : y 0x1B = 0x31 := by
      have := q.1 (idOf k, .set [0x31]) (by simp [before])
      rw [show idOf k = 0x1B by rw [show k = 5 from Fin.ext k5]; rfl] at this
      simpa [VS.mem] using this
    rcases t with t | ⟨u, v, s, e, t⟩
    · rw [carries_solo c] at t
      refine .inl (last c h2 h4 q (Trail.barred (carries_solo c) (fun _ _ s => carry c s) (fun e he x y => ?_) q t))
      simp only [effsOf, goneTurns, List.map_map, List.mem_map, Function.comp] at he
      obtain ⟨j, _, rfl⟩ := he
      intro e q
      have e := e.1
      simp only [star q, tame_star] at e
      cases e
    · have q0 := carry c s q
      have q1 : Has (behind d S) H' b v := carry_fam g5 (power_eff d e) ⟨q0.1, fun a ha => q0.2 a (by simpa using List.all_eq_true.1 g6 a ha)⟩
      obtain ⟨y, m'', hy, q2, t⟩ := Trail.pass (js := goneTurns) g2 g2 (fun j hj x y e => by
        simp only [goneTurns, List.mem_map, List.mem_cons] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        have e := e.2
        rcases hi with rfl | hi
        · rw [show y = x from e]; exact id
        · exact turns_keep g3 i hi x y e) q1 t
      have g2' : m''.carries (behind d S) H' = true := by rcases hy with rfl | rfl <;> exact g2
      exact .inr (last g2' g1 g4 q2 t)
  · rw [EndKind.taken, if_neg k5] at t
    exact .inl (last c h2 h4 q t)

/-! ## The tables for each kind -/

theorem digit_lead : allSlots.all (fun k => leadOk k .digit [0, 1, 2] (topOf k :: digitCells)) = true := by native_decide
theorem digit_tail : allSlots.all (fun k => tailOk k .digit (EndKind.digit.mode k) [0, 1, 2] (topOf k :: digitCells) digitCells) = true := by native_decide
theorem early_lead : allSlots.all (fun k => leadOk k .early [0] [topOf k]) = true := by native_decide
theorem early_tail : allSlots.all (fun k => tailOk k .early (EndKind.early.mode k) [0] [topOf k] []) = true := by native_decide
def countCells : List UInt16 := 0x746 :: digitCells
theorem points_lead : allSlots.all (fun k => leadOk k .points [2] (0x746 :: topOf k :: digitCells)) = true := by native_decide
theorem points_tail : allSlots.all (fun k => tailOk k .points (EndKind.points.mode k) [2, 3] (0x746 :: topOf k :: digitCells) countCells) = true := by native_decide
theorem top_lead : allSlots.all (fun k => leadOk k .top [3] (0x746 :: topOf k :: digitCells)) = true := by native_decide
theorem top_skip : allSlots.all (fun k => tailOk k .top (EndKind.top.mode k) [3] (0x746 :: topOf k :: digitCells) countCells) = true := by native_decide
theorem top_tail : allSlots.all (fun k => tailOk k .top (EndKind.top.modeB k) [4] (0x746 :: waitOf k :: topOf k :: digitCells) countCells) = true := by native_decide
theorem raise_lead : allSlots.all (fun k => leadOk k .raise [3] (0x746 :: topOf k :: digitCells)) = true := by native_decide
theorem raise_tail : allSlots.all (fun k => tailOk k .raise (EndKind.raise.mode k) [3] (0x746 :: topOf k :: digitCells) countCells) = true := by native_decide
theorem wait_lead : allSlots.all (fun k => leadOk k .wait [4] (0x746 :: 0x77F :: waitOf k :: digitCells)) = true := by native_decide
theorem wait_tail : allSlots.all (fun k => tailOk k .wait (EndKind.wait.mode k) [4] (0x746 :: 0x77F :: waitOf k :: digitCells) countCells) = true := by native_decide

end Smb.Level.Play

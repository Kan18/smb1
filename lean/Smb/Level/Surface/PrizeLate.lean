import Smb.Level.Play.Prize
import Smb.Level.Surface.OpenHolds
import Smb.Level.Surface.HitMove

/-!
# 1-1 from the exit pipe on: no block holds a power-up

All that can be hit there is in row 7 of columns 168 to 171: three bricks and the block with a coin (`$C0`). `Opened` says so of every cell of the block buffer but the eight cells `$0698` to `$069F`: row 12, the lower
row of the floor, of columns 184 to 191. They are named (`Deep`).

* `Opened.no_prize`: `Opened` and `Deep` give `NoPrize`.
* `Risen.no_up`, `Risen.deep`: at the exit pipe the sixth slot is no power-up, and `Deep` holds.
* `Hits.Out.hurt`: whoever gets out of control in a frame from normal control, or from the injury, without a power-up is hurt (`$A`) or killed (`$B`).
* `opened_no_up`: the frame theorem `Area.no_up` with `Opened`, and with `Out` read. For `late` and `last`: `late_clock`, `last_fits`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Play.Prize (prizes tileCells NoPrize NoUp Kept)

/-- The cells of the block buffer of which `Opened` says nothing: row 12 of columns 184 to 191. -/
def deepRow : List UInt16 := [0x698, 0x699, 0x69A, 0x69B, 0x69C, 0x69D, 0x69E, 0x69F]
/-- **Asked for by name**: no power-up in the lower row of the floor there. -/
def Deep (r : Ram) : Prop := ∀ a ∈ deepRow, r a ∉ prizes

def bareSheet (S : Bed.Sheet) : Bool := tileCells.all fun a => deepRow.contains a || S.extra.any fun d => d.1 == a && prizes.all fun p => !d.2.mem p
theorem bare_sheets : (bareSheet Open.soonSheet && bareSheet Open.lastSheet) = true := by native_decide

theorem bare_sheet {S : Bed.Sheet} (t : bareSheet S = true) {r : Ram} (h : S.Holds r) (d : Deep r) : NoPrize r := by
  intro a ha p
  have k := List.all_eq_true.1 t a ha
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at k
  rcases k with k | ⟨e, he, rfl, k⟩
  · exact d a k p
  · have := h.1 e he
    rw [k _ p] at this; cases this

/-- **From the exit pipe on no block holds a power-up.** -/
theorem Opened.no_prize {r : Ram} (h : Opened r) (d : Deep r) : NoPrize r := by
  have t := bare_sheets
  rw [Bool.and_eq_true] at t
  exact h.elim (fun h => bare_sheet t.1 h d) fun h => bare_sheet t.2 h d

theorem _root_.Smb.Level.Room.Risen.no_up {c : Plan.Core} (h : Risen c) : NoUp c.p.ram := fun e => by
  have k : (gAt Smb.Bound.Sweep.Rise.arrival.g 0x1B).mem 0x2E = false := by native_decide
  have := h.fits.glob 0x1B
  rw [e, k] at this; cases this

theorem _root_.Smb.Level.Room.Risen.deep {c : Plan.Core} (h : Risen c) : Deep c.p.ram := fun a ha p => by
  have k : (deepRow.all fun a => prizes.all fun p => !(gAt Smb.Bound.Sweep.Rise.arrival.g a).mem p) = true := by native_decide
  have := List.all_eq_true.1 (List.all_eq_true.1 k a ha) _ p
  rw [h.fits.glob a] at this; cases this

/-- **Without a power-up he is hurt or killed.** -/
theorem Hits.Out.hurt {r r' : Ram} (o : Hits.Out r') (k : Kept r r') (e : r 0x0E = 8 ∨ r 0x0E = 0xA) : r' 0x0E = 0xA ∨ r' 0x0E = 0xB := by
  have m : r' 0x0E = 9 ∨ r' 0x0E = 0xA ∨ r' 0x0E = 0xB ∨ r' 0x0E = 0xC := by simpa [Hits.Out, Hits.outV, VS.mem] using o
  rcases k with k | ⟨n9, nC⟩
  · rw [k] at m ⊢
    rcases e with e | e <;> rw [e] at m ⊢ <;> revert m <;> decide
  · rcases m with m | m | m | m
    · exact absurd m n9
    · exact .inl m
    · exact .inr m
    · exact absurd m nC

/-- **A frame from the exit pipe on**, at any size and place, in normal control, hurt, or in another interruption: the sixth slot stays no power-up; and from normal control or an injury he gets out of control only
hurt or killed. -/
theorem opened_no_up {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (task : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xA ∨ c.p.ram 0x0E = 0xC) (op : Opened c.p.ram) (d : Deep c.p.ram) (p : NoUp c.p.ram) :
    ∀ n c', Tick oneOne c n c' → NoUp c'.p.ram ∧ (c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA → Hits.Out c'.p.ram → c'.p.ram 0x0E = 0xA ∨ c'.p.ram 0x0E = 0xB) := by
  intro n c' k
  have x := ((Area.no_up hA he t h0 h100 task (op.no_prize d) p).2 n c' k).2.ram
  exact ⟨x.2.1, fun e o => o.hurt x.2.2 e⟩

#print axioms opened_no_up
end Smb.Level.Surface

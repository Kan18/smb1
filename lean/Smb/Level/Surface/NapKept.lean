import Smb.Level.Surface.NapFrame
import Smb.Level.Surface.NapOwn0
import Smb.Level.Surface.NapOwn1A
import Smb.Level.Surface.NapOwn1B
import Smb.Level.Surface.NapFire
import Smb.Level.Surface.NapStill
import Smb.Level.Surface.NapHead
import Smb.Level.Surface.NapTails
import Smb.Level.Surface.ScoreKept

/-!
# No flat goomba gets up before the last frames

`Naps last q r`: up to charge `last`, a goomba that is flat has at least `last + 21 - q` frames until its interval timer is 0. At the exit pipe both walk. A goomba that is trodden flat gets `$10`, at least `21 * 16` frames,
and the exit pipe is at most `21 * 16 + 1` frames in front of `last + 21` (`naps_kept`). So in a tick up to charge `last - 1` no flat goomba is on its feet behind it, unless it has the state 2, which it has where it falls (`woken_zero`; `Surface/NapRowed.lean`: in their row none falls).
-/
namespace Smb.Level.Surface.Naps
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Score (wakes woken)

variable {k : Foe} {n q : Nat} {c c' : Plan.Core} {r r' : Ram} {f : Prop} {D p : Nat}

/-! ## The level's number

The way from the exit pipe begins at charge 1015 at the earliest: `last + 21 - 1015` is 337, one more than a stomp gives, for the count goes down by one in the frame of the stomp. -/

/-- In front of this charge no flat goomba gets up. -/
def last : Nat := 1331

/-! ## The checks -/

theorem checks : Checks where
  own0 := ⟨_, own0⟩
  own1 o ho := by
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨_, own1_walk⟩
    · exact ⟨_, own1_dead⟩
    · exact ⟨_, own1_off⟩
    · exact ⟨_, own1_flag⟩
  fire p hp := by
    simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, fires_up, by simp⟩
    · exact ⟨_, fires_up, by simp⟩
    · exact ⟨_, fires_none, by simp⟩
    · exact ⟨_, fires_none, by simp⟩
    · exact ⟨_, fires_none, by simp⟩
  still := stills
  six := sixes
  pass := passes
  head := head_ok
  tail := tails

/-! ## From one frame to the next -/

theorem foot_state {l : List UInt8} (h : Has (footC k l) r) : r k.state ∈ l := by simpa [VS.mem] using h (k.state, .set l) (by simp [footC])

/-- Behind a frame a goomba that falls is on its feet, and one that has just been trodden flat is flat. -/
theorem Slot.early (h : Slot k (Lies f D p) r) : Slot k (Early False D p) r := by
  obtain ⟨q, a, _, b⟩ := h
  cases q with
  | walk => exact ⟨.walk, a, by decide, False.elim, fun e => (by cases e)⟩
  | flat => exact ⟨.flat, a, by decide, False.elim, b⟩
  | fresh =>
    refine ⟨.flat, a.left.app fun d hd => ?_, by decide, False.elim, fun _ => b rfl⟩
    rw [List.mem_singleton.1 hd]
    exact VS.sub_sound (by decide : (VS.set [0x10]).sub (bytes fun u => 0 < u && u ≤ 0x10) = true) (a.right (napT k, .set [0x10]) (List.mem_singleton.2 rfl))
  | fell =>
    refine ⟨.walk, fun d hd => ?_, by decide, False.elim, fun e => (by cases e)⟩
    have a : Has (footC k [2]) r := a
    simp only [Nap.cells, footC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact a _ (by simp [footC])
    · exact a _ (by simp [footC])
    · show (VS.set [0, 1, 2, 3]).mem (r k.state) = true
      rw [List.mem_singleton.1 (foot_state a)]; decide
    · exact a _ (by simp [footC])
  | dead => exact ⟨.dead, a, by decide, False.elim, fun e => (by cases e)⟩
  | off => exact ⟨.off, a, by decide, False.elim, fun e => (by cases e)⟩
  | flag => exact ⟨.flag, a, by decide, False.elim, fun e => (by cases e)⟩

/-- In front of a frame: a slot whose state is 4 does not walk. -/
theorem Slot.told (h : Slot k (Early False D p) r) : Slot k (Early (r k.state = 4) D p) r := by
  obtain ⟨q, a, m, _, b⟩ := h
  refine ⟨q, a, m, fun e w => ?_, b⟩
  subst w
  have := foot_state (l := [0, 1, 2, 3]) a
  rw [e] at this
  revert this; decide

/-! ## The class -/

def Naps (q : Nat) (r : Ram) : Prop := q ≤ last → Front False False (last + 21 - q) (last + 21 - q) r

theorem nap_tick (h : Naps q c.p.ram) (l : 1015 ≤ q) (hq : q < last) (b : Smb.Level.Surface.Common.Busied n q c) {m : Nat} (t : Tick oneOne c m c') :
    Behind (c.p.ram (Foe.state 0) = 4) (c.p.ram (Foe.state 1) = 4) (last + 21 - q) (last + 21 - q) c'.p.ram := by
  obtain ⟨p, s⟩ := h (Nat.le_of_lt hq)
  have hq : q < 1331 := hq
  have e : last + 21 - q = 1352 - q := rfl
  rw [e] at s ⊢
  exact nap_frame checks (by omega) (by omega) (by omega) (by omega) b.roamed.entry b.roams ⟨p, s.zero.told, s.one.told, s.others⟩ m c' t

theorem Behind.front {f0 f1 : Prop} {E F : Nat} (h : Behind f0 f1 E F r) : Front False False (E - 1) (F - 1) r :=
  let ⟨p, s⟩ := h
  ⟨p, s.zero.early, s.one.early, s.others⟩

theorem arrival_walks : (([0, 1] : List Foe).all fun k => (footC k [0, 1, 2, 3]).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.naps (h : Risen c) (D : Nat) : Front False False D D c.p.ram := by
  have w (k : Foe) (hk : k ∈ ([0, 1] : List Foe)) (p : Nat) : Slot k (Early False D p) c.p.ram :=
    ⟨.walk, fun d hd => VS.sub_sound (List.all_eq_true.1 (List.all_eq_true.1 arrival_walks k hk) d hd) (h.fits.glob _), by decide, False.elim, fun e => (by cases e)⟩
  obtain ⟨H, _⟩ := h.herd
  exact ⟨_, w 0 (by decide) _, w 1 (by decide) _, H.rest, H.six, rfl⟩

/-- **It is carried.** -/
theorem naps_kept : Smb.Level.Surface.Common.Kept fun q c => 1015 ≤ q ∧ Naps q c.p.ram where
  start a _ h := ⟨a, fun _ => h.naps _⟩
  next _ s b t _ := ⟨Nat.le_succ_of_le s.1, fun hq => by
    have := (nap_tick s.2 s.1 hq b t).front
    rwa [Nat.sub_sub] at this⟩

/-! ## No flat goomba is on its feet -/

/-- No goomba falls. -/
def Firm (r : Ram) : Prop := ∀ k ∈ ([0, 1] : List Foe), r k.on = 1 → r k.kind = 6 → r k.state ≠ 2

theorem wakes_zero {s : Ram} (hk : k ∈ ([0, 1] : List Foe)) (h : Slot k (Lies (s k.state = 4) D p) r) (u : Firm r) : wakes k s r = 0 := by
  unfold wakes
  refine ite_eq_right fun ⟨e, on, kind, st⟩ => ?_
  obtain ⟨q, a, l, _⟩ := h
  have no (l : List UInt8) (h : r k.state ∈ l) (o : ∀ u ∈ l, u ∉ ([0, 1, 3] : List UInt8)) : False := by
    have := o _ h
    have w := u k hk on kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at st this
    rcases st with x | x | x | x
    · exact this (.inl x)
    · exact this (.inr (.inl x))
    · exact w x
    · exact this (.inr (.inr x))
  cases q with
  | walk => exact l e rfl
  | flat => exact no _ (foot_state a.left) (by decide)
  | fresh => exact no _ (foot_state a.left) (by decide)
  | fell => exact no _ (foot_state (l := [2]) a) (by decide)
  | dead => exact no Score.deads (by simpa [VS.mem, deadC, Score.deads] using a (k.state, .set Score.deads) (by simp [Nap.cells, deadC, Score.deads])) (by decide)
  | off =>
    have : r k.on = 0 := by simpa [VS.mem] using a (k.on, .set [0]) (by simp [Nap.cells, offC])
    rw [on] at this; revert this; decide
  | flag =>
    have : r k.kind = 0x31 := by simpa [VS.mem] using a (k.kind, .set [0x31]) (by simp [Nap.cells, flagC])
    rw [kind] at this; revert this; decide

/-- **Nobody wakes**, unless it falls. -/
theorem woken_zero (h : Naps q c.p.ram) (l : 1015 ≤ q) (hq : q < last) (b : Smb.Level.Surface.Common.Busied n q c) {m : Nat} (t : Tick oneOne c m c') (u : Firm c'.p.ram) :
    woken c.p.ram c'.p.ram = 0 := by
  obtain ⟨p, s⟩ := nap_tick h l hq b t
  show wakes 0 _ _ + wakes 1 _ _ = 0
  rw [wakes_zero (by decide) s.zero u, wakes_zero (by decide) s.one u]

#print axioms naps_kept
#print axioms woken_zero
end Smb.Level.Surface.Naps

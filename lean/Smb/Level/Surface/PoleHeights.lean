import Smb.Level.Surface.PoleFalls

/-!
# No low grab off the floor, from the collision alone

`no_low_grab` asks of each frame that he comes to `$A5` or more only beside the base block (`beside`) and at most 4 pixels deep into the floor (`soft`). Both
follow from what the collision does to his height. `Steps` is a frame with `Falls` in their place: the collision leaves his height and vertical speed alone, ends
his rise, or lands him; and `Topped`: he is not left falling at `$A0` to `$A4` over the block, on whose top he lands. The native check `topRule` is these two.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- **What the collision does to a height**, `b` before it. -/
inductive Falls (c : Foot) (b : AirS) (c' : Foot) : Prop
  | air : c'.air = b → (c'.st = 0 → c.st = 0 ∧ b = c.air) → Falls c b c'
  | bump : 0x8000 ≤ b.w → c'.st ≠ 0 → c'.air = bumped b → Falls c b c'
  | land : c'.st = 0 → c'.air = landed b → Falls c b c'

/-- Falling in the first 5 pixels of the base block's row, he is beside the block. -/
def Topped (c : Foot) : Prop := c.st ≠ 0 → 0xA000 ≤ c.air.p → c.air.p < 0xA500 → c.air.w < 0x8000 → beside (c.p / 16) = true

/-- **One frame**: `Nears` without `beside` and `soft`. -/
inductive Steps (c c' : Foot) : Prop
  | idle : c'.p = c.p → c'.st = c.st → c'.air = c.air → (c'.x = { c.x with v := c'.x.v } ∨ c'.x = stopped c.x c'.x.v) → (c'.x.v = c.x.v ∨ c'.x.v = 0) → Steps c c'
  | step {y : X} {m : Int} {b : AirS} : Moved c y m b → Lands y m b c' → Falls c b c' → Topped c' → Steps c c'

/-- What holds of his height between frames. -/
structure Level (c : Foot) : Prop where
  fair : Fair c.air
  row : c.st = 0 → c.air.p &&& 0xF00 = 0
  top : Topped c
  deep : c.air.p < 0xB000 ∨ c.st = 0 ∧ 0xB000 ≤ c.air.p ∧ c.air.p < 0xB100

theorem u16_dn {w : UInt16} (h : ¬ w < 0x8000) : 0x8000 ≤ w := by bv_decide
theorem u16_b5 {p : UInt16} (h : p < 0xB100) : p < 0xB500 := by bv_decide
theorem u16_b05 {p : UInt16} (h : p < 0xB000) : p < 0xB500 := by bv_decide
theorem u16_a5b {p : UInt16} (h : p < 0xA500) : p < 0xB000 := by bv_decide
theorem row_a5 {p : UInt16} (h : p &&& 0xF00 = 0) (a : 0xA500 ≤ p) (b : p < 0xB000) : False := by bv_decide
theorem row_land (p : UInt16) : (p &&& 0xF0FF) &&& 0xF00 = 0 := by bv_decide
/-- From above the block's row he does not come to `$A5`. -/
theorem fall_top {p w : UInt16} (s : (p &&& 0xFFF) + w < 0x1500) (d : w < 0x8000) (a : p < 0xA500) (b : 0xA500 ≤ p + w) : 0xA000 ≤ p := by bv_decide
theorem fall_soft {p w : UInt16} (s : (p &&& 0xFFF) + w < 0x1500) (d : w < 0x8000) (a : p < 0xB000) : p + w < 0xB500 := by bv_decide

theorem way_p {a b : AirS} (h : b ∈ airWays a) : b.p = a.p + a.w := by
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  rfl

/-- **`beside` and `soft`**, and the movement keeps `Fair`. -/
theorem Level.moved {c : Foot} (l : Level c) {y : X} {m : Int} {b : AirS} (mv : Moved c y m b) :
    (c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) ∧ b.p < 0xB500 ∧ Fair b := by
  cases mv with
  | ground s _ => exact ⟨fun h k => (u16_absurd h k).elim, l.deep.elim u16_b05 fun h => u16_b5 h.2.2, l.fair⟩
  | jump s _ hi _ =>
    have fair := leap_fair (l.row s) c.x.xa
    rcases u16_split c.air.p 0xA500 with h | h
    · have up := leap_up hi h c.x.xa
      exact ⟨fun _ k => (u16_absurd up k).elim, u16_b05 (u16_a5b up), fair⟩
    · refine ⟨fun k => (u16_absurd k h).elim, ?_, fair⟩
      have fl := l.deep.elim (fun k => (row_a5 (l.row s) h k).elim) (·.2)
      have := leap_floor fl.1 fl.2 c.x.xa
      split at this
      · rw [this]; exact u16_b05 heights.1.2.1
      · exact u16_b05 (heights.2.2 _ this).1.2.1
  | flight s _ hi _ _ way =>
    have low := l.deep.resolve_right fun h => s h.1
    have e := way_p way
    refine ⟨?_, ?_, l.fair.ways way⟩
    · intro a k
      by_cases d : c.air.w < 0x8000
      · exact l.top s (fall_top (l.fair.short d) d a (e ▸ k)) a d
      · exact (u16_absurd (u16_le_lt (up_way way hi d) a) k).elim
    · by_cases d : c.air.w < 0x8000
      · rw [e]; exact fall_soft (l.fair.short d) d low
      · exact u16_b05 (u16_le_lt (up_way way hi d) low)

theorem Level.next {c c' : Foot} (l : Level c) (s : Steps c c') : Level c' ∧ Nears c c' := by
  cases s with
  | idle hp hs ha hx hv =>
    refine ⟨⟨by rw [ha]; exact l.fair, by rw [ha, hs]; exact l.row, ?_, by rw [ha, hs]; exact l.deep⟩, .idle hp hs ha hx hv⟩
    unfold Topped; rw [ha, hs, hp]; exact l.top
  | @step y m b mv ld f top =>
    obtain ⟨side, soft, fair⟩ := l.moved mv
    refine ⟨⟨?_, ?_, top, ?_⟩, .step mv side soft ld⟩
    · cases f with
      | air h _ => rw [h]; exact fair
      | bump up _ h => rw [h]; exact fair.bump up
      | land _ h => rw [h]; exact fair.lands
    · intro z
      cases f with
      | air h k => rw [h, (k z).2]; exact l.row (k z).1
      | bump _ n _ => exact absurd z n
      | land _ h => rw [h]; exact row_land _
    · rcases u16_split b.p 0xA500 with h | h
      · exact .inl (u16_a5b (ld.high h).1)
      · rcases u16_split b.p 0xB000 with k | k
        · left
          by_cases d : b.w < 0x8000
          · rw [(ld.sinks h k d).2]; exact k
          · rcases (ld.rises h k (u16_dn d)).2 with e | e
            · rw [e]; exact k
            · rw [e.1]; exact k
        · have := ld.floor k
          exact .inr ⟨this.1, this.2.1, this.2.2.1⟩

/-- **Where the paths start.** -/
structure Comes (c : Foot) : Prop where
  arrives : Arrives c
  fair : Fair c.air
  row : c.st = 0 → c.air.p &&& 0xF00 = 0
  top : Topped c

theorem Comes.level {c : Foot} (s : Comes c) : Level c := by
  refine ⟨s.fair, s.row, s.top, ?_⟩
  rcases s.arrives.place with h | ⟨h | h, _⟩
  · exact .inl (u16_a5b h)
  · exact .inr ⟨h.1, h.2.1, h.2.2.1⟩
  · exact .inl h.2.2.1

/-- **On no path does his routine take him to a low grab** at pixel 3158 or 3159: `no_low_grab` without `beside` and `soft`. -/
theorem no_low_grab_steps {w : Nat → Foot} (start : Comes (w 0)) {n : Nat} (path : ∀ i, i < n → Steps (w i) (w (i + 1))) {y : X} {m : Int} {b : AirS}
    (mv : Moved (w n) y m b) : ¬ LowGrab m b := by
  have all : ∀ i, i ≤ n → Level (w i) := by
    intro i
    induction i with
    | zero => intro _; exact start.level
    | succ i ih => intro h; exact ((ih (by omega)).next (path i (by omega))).1
  exact no_low_grab start.arrives (fun i h => ((all i (by omega)).next (path i h)).2) mv ((all n (Nat.le_refl n)).moved mv).1

#print axioms no_low_grab_steps
end Smb.Level.Surface

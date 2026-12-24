import Smb.Level.Play.BounceRace
import Smb.Level.Surface.BlocksLoud
import Smb.Level.Surface.HurtPays
import Smb.Level.Surface.NapRowed
import Smb.Level.Surface.SixKept
import Smb.Level.Surface.StrikeTick
import Smb.Level.Surface.CommonBase

/-!
# In front of a grab no block bounces

`Hushed` is carried beside `Base` (`hushed_carried`), if the goombas are known to be in their row up to charge `race.until_` (`Rowed`). `Hushed.idle` is `Remains.idle`.

* Frames in which something scores (`Loud`) are at most 7: 6 for the two goombas (`Count`), as none of them gets up before charge 1331 (`Naps`), and one for his injury: he is not small in front of it and small behind it (`coat`).
* He strikes nothing from pixel 2751 on. The pieces of a brick fly 74 frames, and the tiles are back after 27, and 5 more for each score. So the blocks are at rest from pixel 2938.5 on, or at charge 1328; or he is too late for
  pixel 3155.5 (`Bounce.Race`).
-/
namespace Smb.Level.Surface.Blocks
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Bounce (Race Advance AtRest Life maxRuns Loud)
open Common (Path Sick Leapt Raised Busied Carried)
open Score (Count paid)

variable {n q B : Nat} {c c' : Plan.Core} {r r' : Ram}

/-! ## The level's numbers, places in 1/256 pixel -/

/-- He is right of pixel 3155.5 where a grab is to be looked at, at charge 1415 at the latest (`Remains.idle`). -/
def race : Race := { lastHit := Unstruck.from_, rim := 752256, scores := 7, goal := 807808, stop := 1415, until_ := 1328 }
theorem race_fits : race.Fits := ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-! ## The scores that are left -/

/-- He can be hurt once. -/
def coat (r : Ram) : Nat := if r 0x756 = 0 then 0 else 1
/-- **At most `s` frames can still score.** -/
def Dues (s : Nat) (r : Ram) : Prop := ∃ w, Count w r ∧ w + coat r ≤ s

/-- What a tick does to his size and to `$747`. -/
structure Pays (r r' : Ram) : Prop where
  coat : coat r' ≤ coat r
  hit : r' 0x747 = 0xFF → r 0x747 = 0xFF ∨ Blocks.coat r' + 1 ≤ Blocks.coat r
  slim : r' 0x0E = 0xA → r' 0x756 = 0
  gains : pace r' ≤ pace r + 640

theorem coat_small (h : r 0x756 = 0) : coat r = 0 := by unfold coat; exact ite_eq_left h
theorem coat_big (h : r 0x756 ≠ 0) : coat r = 1 := by unfold coat; exact ite_eq_right h
theorem coat_le (r : Ram) : coat r ≤ 1 := by unfold coat; split <;> decide

theorem pays (hB : B < 801280) (hq : q < 1415) (b : Common.Base q c) (slim : c.p.ram 0x0E = 0xA → c.p.ram 0x756 = 0) (x : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Common.Charted c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (o : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : Pays c.p.ram c'.p.ram := by
  have calm (y : Path n q c ∨ Leapt n q c) : Pays c.p.ram c'.p.ram := by
    have C : Common.Calm n q c := y
    have g := Common.calm_gains y t o H
    rcases o with e8 | eA
    · have on := Common.bare_plays C.bare (by omega) (by unfold Leaves; rw [C.play.mode]; decide) t
      refine ⟨?_, fun k => ?_, fun k => ?_, g⟩
      · by_cases z : c.p.ram 0x756 = 0
        · rw [coat_small (Common.calm_small C.bare (by omega) C.play z t on (.inl e8)).2]; exact Nat.zero_le _
        · rw [coat_big z]; exact coat_le _
      · rw [Common.calm_free y K (by omega) t e8] at k; exact absurd k (by decide)
      · rw [e8] at k; exact absurd k (by decide)
    · obtain ⟨_, S⟩ := H C.play.mode eA
      obtain ⟨z, z'⟩ := Common.calm_slim C hq t eA S
      exact ⟨by rw [coat_small z']; exact Nat.zero_le _, fun _ => .inr (by rw [coat_small z', coat_big z]; decide), fun _ => z', g⟩
  rcases x with h | h | h
  · exact calm (.inl h)
  · have e := Common.sick_ends b.1.bare hB hq h t o
    have z := e.small (slim h.does)
    exact ⟨by rw [coat_small z]; exact Nat.zero_le _, fun k => .inl (e.count k), fun _ => z, e.gains⟩
  · exact calm (.inr h)

/-! ## A tick -/

theorem pace_same (e : ∀ a ∈ Strike.restL, r' a = r a) : pace r' = pace r := by
  have e {a : UInt16} (h : a ∈ Strike.restL) := e a h
  simp only [Stride.pace, q32, Bound.SpeedLink.HC.D, Bound.SpeedLink.HC.L, Bound.SpeedLink.HC.P, Bound.SpeedLink.hc, e (a := 0x71A) (by decide), e (a := 0x71C) (by decide), e (a := 0x6D) (by decide), e (a := 0x86) (by decide),
    e (a := 0x400) (by decide)]
  rfl

/-- **What a tick does**, with the scores that it takes. -/
theorem goes_on {s s' : Nat} (w : Strike.Went (Strike.Near r) r r') (g : pace r' ≤ pace r + 640) (few : s' ≤ s) (l : Loud r r' → r 0x747 ≠ 0xFF ∨ r' 0x747 ≠ 0xFF → s' + 1 ≤ s) : Advance race.toRange pace s s' r r' := by
  cases w with
  | paused same sent rest => exact .paused same sent (Nat.le_of_eq (pace_same rest)) few
  | turn t ran =>
    by_cases k : Loud r r'
    · refine .loud t g (l k ?_)
      by_cases f : r 0x747 = 0xFF
      · exact .inr (ran f)
      · exact .inl f
    · exact .quiet t k g few
  | struck a life => exact .strike life (Nat.le_of_lt a) g few

/-! ## The class -/

/-- **What is carried.** -/
structure Hushed (q : Nat) (r : Ram) : Prop where
  late : 1015 ≤ q
  life : ∀ k, Life k maxRuns r
  /-- The sixth slot has no number. -/
  six : r 0x131 = 0
  naps : Naps.Naps q r
  slim : r 0x0E = 0xA → r 0x756 = 0
  race : Bounce.Settled Blocks.race pace Dues q r

theorem _root_.Smb.Level.Room.Risen.hushed (h : Risen c) (hq : 1015 ≤ q) (d : Unit.Departs q c.p.ram) : Hushed q c.p.ram where
  late := hq
  life := (Strike.kept_life.start hq d h).2
  six := h.six
  naps _ := h.naps _
  slim e := by have e8 : c.p.ram 0x0E = 8 := h.cells (by decide); rw [e8] at e; exact absurd e (by decide)
  race := .start h.at_rest (s := 7) (by decide) ⟨Score.most, h.count, by have := coat_le c.p.ram; unfold Score.most; omega⟩

/-- **A tick**: `Hushed` behind it, and what it does to the blocks and the scores, for whatever else is counted by them. `row`: the goombas are in their row behind it, up to charge 1328. -/
theorem Hushed.steps (hB : B < 801280) (hq : q < 1415) (b : Common.Base q c) (s : Hushed q c.p.ram) (x : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Common.Charted c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (o : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (row : q + 1 ≤ Blocks.race.until_ → Lanes.Rowed c'.p.ram) :
    Hushed (q + 1) c'.p.ram ∧ (q < Blocks.race.until_ → ∀ s, Dues s c.p.ram → ∃ s', Advance Blocks.race.toRange pace s s' c.p.ram c'.p.ram ∧ Dues s' c'.p.ram) ∧ ∃ s s', Advance Blocks.race.toRange pace s s' c.p.ram c'.p.ram := by
  have y : Busied n q c := x.elim Path.busied (·.elim (Sick.busied hB) Leapt.busied)
  have w := (y.went b.1 (by omega) s.life 1 c' t).2
  have p := pays hB hq b s.slim x K H t o
  have any : ∃ s s', Advance Blocks.race.toRange pace s s' c.p.ram c'.p.ram := ⟨1, 0, goes_on w p.gains (by decide) fun _ _ => Nat.le_refl _⟩
  have each : q < Blocks.race.until_ → ∀ s, Dues s c.p.ram → ∃ s', Advance Blocks.race.toRange pace s s' c.p.ram c'.p.ram ∧ Dues s' c'.p.ram := fun e m k => by
    obtain ⟨v, C, f⟩ := k
    obtain ⟨v', g, C'⟩ := y.count C t
    have e' : q < 1328 := e
    rw [Naps.woken_rowed s.naps s.late (by show q < 1331; omega) y t (row e)] at g
    have pc := p.coat
    refine ⟨v' + coat c'.p.ram, goes_on w p.gains (by omega) fun l f7 => ?_, v', C', Nat.le_refl _⟩
    rcases loud_paid C s.six l with a | a
    · omega
    · have := (p.hit a).resolve_left (f7.resolve_right fun k => k a)
      omega
  refine ⟨⟨Nat.le_succ_of_le s.late, w.life s.life, y.six (by omega) b.2.1 s.six t, fun e => ?_, p.slim, s.race.next race_fits hq each any⟩, each, any⟩
  have := (Naps.nap_tick s.naps s.late e y t).front
  rwa [Nat.sub_sub] at this

/-- **`Hushed` is carried** beside any `R` that says that the goombas are in their row up to charge 1328. -/
theorem hushed_carried {R : Smb.Level.Cls} (hB : B < 801280) (rows : Carried B R) (says : ∀ {q c}, R q c → q ≤ race.until_ → Lanes.Rowed c.p.ram) : Carried B fun q c => R q c ∧ Hushed q c.p.ram where
  start a d h := ⟨rows.start a d h, h.hushed a d⟩
  next hq b s x K H t o :=
    have row := rows.next hq b s.1 x K H t o
    ⟨row, (s.2.steps hB hq b x K H t o (says row)).1⟩

/-! ## In front of a grab -/

/-- **At pixel 3155.5 they are at rest.** -/
theorem Hushed.idle (h : Hushed q c.p.ram) (hq : q < 1416) (p : Path n q c) (far : 807808 ≤ placeR c.p.ram) : Map.Known Home.idle c.p.ram := by
  have pl := p.toHim.bare.placed.1
  obtain ⟨a, b, d, e⟩ := h.race.rest (show q ≤ 1415 by omega) (show 807808 ≤ pace c.p.ram by omega) (by decide)
  intro x hx
  simp only [Home.idle, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [VS.mem, a, b, d, e]

#print axioms hushed_carried
#print axioms Hushed.idle
end Smb.Level.Surface.Blocks

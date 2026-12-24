import Smb.Level.Surface.Route
import Smb.Level.Surface.Checked
import Smb.Level.Pipe.Checked
import Smb.Level.Surface.ApproachAny
import Smb.Level.Surface.Drop
import Smb.Level.Room.Brought
import Smb.Level.Room.RiseCount
import Smb.Level.OneOne

/-!
# A bound for every way through 1-1

`whole_bound`: the graph of the surface (`Route`) with the bonus pipe's way added: down the pipe (91 frames), the bonus room (`RoomLeg d`, d frames; a death there is `Drop`),
the side pipe and the rise (282), and from the exit pipe 213 frames short of the flagpole's lane (`approach_any`). Then the ending takes 140 frames more
than there are units on the game timer. With d = 111 the last run of the level's own code is not before charge 1738.

This is not sharp: the best run known is at 1910. Missing are 18 frames of small Mario's start from rest, the last 9 frames before he holds the pole, the
walk to the castle (126), and the 21-frame steps of `$77F` (up to 20).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level
open Smb.Bound.Sweep (Aligned carried)
open Smb.Level.Room (Sinking RoomStart Siding Risen)

/-- The clock of a leg may start anywhere. -/
theorem _root_.Smb.Level.Leg.ahead {S : Spec} {T : Nat} {A E : Cls} (d : Nat) (h : Leg S (T + d) A E) :
    Leg S T (fun q c => A (q + d) c) fun q c => E (q + d) c := by
  intro q₀ c₀ a q c path hq hn
  have lift : ∀ {q c}, Until S (fun q c => E (q + d) c) q₀ c₀ q c → Until S E (q₀ + d) c₀ (q + d) c := by
    intro q c path
    induction path with
    | start => exact .start
    | @tick q n _ _ p ne t ih =>
      have := Until.tick ih (ne.imp (fun e => by omega) id) t
      rwa [show q + d + n = q + n + d by omega] at this
  exact h (q₀ + d) c₀ a (q + d) c (lift path) (by omega) (hn.imp (fun e => by omega) id)

/-- A start behind the deadline asks for nothing. -/
theorem _root_.Smb.Level.Leg.before {S : Spec} {T : Nat} {A E : Cls} (h : Leg S T (fun q c => q < T ∧ A q c) E) : Leg S T A E :=
  fun q₀ c₀ a q c path hq hn => h q₀ c₀ ⟨Nat.lt_of_le_of_lt path.le hq, a⟩ q c path hq hn

/-- What the bonus room has to give: from control there he gets to the side pipe, `d` frames later at the earliest, and the game timer runs on; or he
falls out of the picture and dies. Before the deadline the timer has at least 200 units left. -/
def RoomLeg (d : Nat) : Prop := ∀ L T start : Nat, T + 4824 ≤ L → Leg oneOne T
  (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ left c.p.ram + q)
  fun q c => (start + d ≤ q ∧ Siding c ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ left c.p.ram + q) ∨ (start ≤ q ∧ Fallout c)

/-- At charge `s` or later, with 9787 + `e` on the timer and the charge together; or 586 + `d` charges later than that, when he went into the
pipe at the very end. Then only the charge matters, and that the timer does not run out. -/
def Ahead (d s e q : Nat) (r : Ram) : Prop := s ≤ q ∧ 9787 + e ≤ left r + q ∨ s + 586 + d ≤ q ∧ 9000 ≤ left r + q

inductive Place
  | old (i : Node) | sink | room | fallout | side | risen | late

/-- The states between the legs. `d` is what the bonus room takes, `T` the deadline. -/
def places (d T : Nat) : Place → Cls
  | .old i => nodes i
  | .sink => fun q c => Ahead d 531 0 q c.p.ram ∧ Sinking c ∧ Timer c.p.ram
  | .room => fun q c => Ahead d 622 67 q c.p.ram ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram
  | .fallout => fun q c => 622 ≤ q ∧ Fallout c
  | .side => fun q c => Ahead d (622 + d) 67 q c.p.ram ∧ Siding c ∧ c.p.ram 0x787 ≤ 0x18
  | .risen => fun q c => Ahead d (904 + d) 325 q c.p.ram ∧ Risen c
  | .late => fun q c => 1117 + d ≤ q ∧ Entry near.Between c ∧ Aligned c ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ ¬ Down c.p.ram ∧
      T ≤ q + count c.p.ram + 140 ∧ 9600 ≤ left c.p.ram + q

variable {d T : Nat}

theorem Sunk.place (hd : d ≤ 111) {q : Nat} {c : Plan.Core} (h : Sunk q c) : places d T .sink q c :=
  ⟨h.clock.imp (fun e => ⟨h.bonus.1, e⟩) fun e => ⟨by omega, by omega⟩, h.bonus.2, h.timer⟩

theorem onward (hd : d ≤ 111) {q : Nat} {c : Plan.Core} (h : Onward q c) : ∃ j, places d T j q c :=
  h.elim (fun ⟨i, h⟩ => ⟨.old i, h⟩) fun h => ⟨.sink, h.place hd⟩

/-- Two ways to be ahead, one leg for each. -/
theorem sink_leg : Leg oneOne T (places d T .sink) (places d T .room) := by
  rintro q₀ c₀ ⟨a, s, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (Room.into_room_left 9787 T 531).mono (A' := fun q c => 531 ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ 9787 ≤ left c.p.ram + q)
      (fun _ _ h => h) (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.inl ⟨h1, h5⟩, h2, h3, h4⟩) q₀ c₀ ⟨a, s, t.digits, t.clock, l⟩
  · exact (Room.into_room_left 9000 T (1117 + d)).mono (A' := fun q c => 1117 + d ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ 9000 ≤ left c.p.ram + q)
      (fun _ _ h => h) (fun q c _ ⟨h1, h2, h3, h4, h5⟩ => ⟨.inr ⟨by omega, by omega⟩, h2, h3, h4⟩) q₀ c₀ ⟨by omega, s, t.digits, t.clock, l⟩

theorem room_place (R : RoomLeg d) (hT : T ≤ 1910) : Leg oneOne T (places d T .room) fun q c => places d T .side q c ∨ places d T .fallout q c := by
  rintro q₀ c₀ ⟨a, s, k, t⟩
  rcases a with ⟨a, l⟩ | ⟨a, l⟩
  · exact (R (9787 + 67) T 622 (by omega)).mono (A' := fun q c => 622 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧
      9787 + 67 ≤ left c.p.ram + q) (fun _ _ h => h) (fun q c _ h => h.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨.inl ⟨h1, h4⟩, h2, h3⟩) id) q₀ c₀ ⟨a, s, k, t, l⟩
  · exact (R 9000 T (1208 + d) (by omega)).mono (A' := fun q c => 1208 + d ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧
      9000 ≤ left c.p.ram + q) (fun _ _ h => h)
      (fun q c _ h => h.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨.inr ⟨by omega, h4⟩, h2, h3⟩) fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) q₀ c₀ ⟨by omega, s, k, t, l⟩

theorem fallout_place : Leg oneOne T (places d T .fallout) fun q c => ∃ j, places d T j q c :=
  (drop_leg T 622).mono (fun _ _ h => h) fun q c _ ⟨le, h⟩ => by
    rcases h with h | h | h
    · exact ⟨.old .page, by omega, h⟩
    · exact ⟨.old .page5, by omega, h⟩
    · exact ⟨.old .half, by omega, h⟩

theorem side_place : Leg oneOne T (places d T .side) (places d T .risen) := by
  rintro q₀ c₀ ⟨a, s, k⟩
  have k' : (c₀.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 k
  refine (Room.rise_count T q₀ (count c₀.p.ram)).mono (A' := fun q c => q₀ ≤ q ∧ Siding c ∧ count c.p.ram = count c₀.p.ram) (fun _ _ h => h)
    (fun q c _ ⟨h1, h2, h3⟩ => ⟨?_, h2⟩) q₀ c₀ ⟨Nat.le_refl _, s, rfl⟩
  have e : left c.p.ram = 24 * count c.p.ram + 24 := by unfold Play.left; rw [h2.timer.2.2]; rfl
  unfold Ahead at a ⊢
  rw [e]
  unfold Play.left at a
  omega

theorem risen_place (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (hT : T ≤ 1910)
    (total : ∀ q n, 1117 + d ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) (late : T ≤ 1703 + 2 * d) :
    Leg oneOne T (places d T .risen) fun q c => ∃ j, places d T j q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, s⟩
  have a' : 9000 ≤ left c₀.p.ram + q₀ := by unfold Ahead at a; omega
  refine (approach_any K1 K2 (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) (by omega)).mono (A' := fun q c => q₀ ≤ q ∧ Risen c ∧
      c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram) (fun q c h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩)
    (fun q c hq ⟨k, h1, h2, p, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, rfl, Nat.le_refl _⟩
  have l := p.ticking.left
  have cl : (c.p.ram 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 p.ticking.timer.clock
  rcases x with ⟨e, s, dn⟩ | f | f
  · refine ⟨.late, ?_, s.near.1, s.near.2, p.pole, p.up, dn, ?_, by rcases a with a | a <;> omega⟩
    · rcases a with a | a <;> omega
    · rcases a with a | a
      · refine total q _ (by omega) ?_
        unfold Play.left at *; omega
      · omega
  · exact ⟨.old .dead, by rcases a with a | a <;> omega, f.fallen p.up, .inr (by rcases a with a | a <;> omega)⟩
  · refine ⟨.sink, ?_, f.sinking p (by omega), p.ticking.timer⟩
    rcases a with a | a
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

theorem late_place (hT : T ≤ 1910) (low : 1310 ≤ T) : Leg oneOne T (places d T .late) fun q c => ∃ j, places d T j q c := by
  have e : T + (1910 - T) = 1910 := by omega
  have h := last_leg
  rw [← e] at h
  refine ((h.ahead (1910 - T)).since (start := 1117 + d)).mono (fun q c ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩)
    fun q c hq ⟨h1, h2⟩ => ?_
  rcases h2 with p | ⟨s, u, l⟩
  · exact ⟨.old .dead, by omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
  · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩

/-! ## The bound -/

/-- **Every way through 1-1**: with a bonus room of at least `d` frames the level is not left before charge `T`. -/
theorem whole (R : RoomLeg d) (hd : d ≤ 111) (hT : T ≤ 1910) (low : 1310 ≤ T) (total : ∀ q n, 1117 + d ≤ q → 10088 ≤ q + 24 * n → T ≤ q + n + 140) (late : T ≤ 1703 + 2 * d) :
    oneOne.Bound (32 + T + 1) := by
  have P1 := Pipe.blank_checks
  have P2 := Pipe.cap_checks
  refine bound_of_paths (A := places d T) (fun c h => ⟨.old .boot, rfl, h⟩) fun i => ?_
  have on {A E : Cls} (h : Leg oneOne T A E) (out : ∀ q c, E q c → ∃ j, places d T j q c) :
      Leg oneOne T (fun q c => A q c ∧ FromBoot oneOne q c) fun q c => FromBoot oneOne q c → ∃ j, places d T j q c :=
    h.mono (fun _ _ h => h.1) fun q c _ e _ => out q c e
  have old {q : Nat} {c : Plan.Core} (h : ∃ i, nodes i q c) : ∃ j, places d T j q c := h.elim fun i h => ⟨.old i, h⟩
  have late_ : Leg oneOne 1910 (nodes .last) fun q c => ∃ j, places d T j q c := by
    refine (from_late.since (start := 1424)).mono (fun _ _ h => h) fun q c _ ⟨h1, h2⟩ => ?_
    rcases h2 with f | ⟨s, u, l⟩
    · exact ⟨.old .dead, by omega, f, .inr (by omega)⟩
    · exact ⟨.sink, .inr ⟨by omega, by omega⟩, s, u.timer⟩
  match i with
  | .old .boot => exact on (from_boot.deadline hT) fun _ _ => old
  | .old .dead => exact on (from_dead.deadline hT) fun _ _ => old
  | .old .over => exact on (from_over.deadline hT) fun _ _ => old
  | .old .last => exact on (late_.deadline hT) fun _ _ h => h
  | .old .page =>
    exact ((from_page P1 P2 walk_checks near_checks (.inl ⟨rfl, Nat.le_refl _⟩) (.inl rfl)).deadline hT).mono (fun _ _ h => h) fun _ _ _ h _ => onward hd h
  | .old .page5 =>
    exact ((from_page P1 P2 walk_checks near_checks (.inr (Nat.le_refl _)) (.inr rfl)).deadline hT).mono (fun _ _ h => h) fun _ _ _ h _ => onward hd h
  | .old .half => exact ((from_half P1 P2 walk_checks near_checks).deadline hT).mono (fun _ _ h => h) fun _ _ _ h _ => onward hd h
  | .sink => exact on sink_leg fun _ _ h => ⟨.room, h⟩
  | .room => exact on (room_place R hT) fun _ _ h => h.elim (fun h => ⟨.side, h⟩) fun h => ⟨.fallout, h⟩
  | .fallout => exact on fallout_place fun _ _ h => h
  | .side => exact on side_place fun _ _ h => ⟨.risen, h⟩
  | .risen => exact on (risen_place walk_checks near_checks hT total late) fun _ _ h => h
  | .late => exact on (late_place hT low) fun _ _ h => h

/-- With the 111 frames of the bonus room: **no clean input shorter than 1771 frames leaves World 1-1.** -/
theorem whole_111 (R : RoomLeg 111) : Plan.CpuCleanBound 1771 :=
  (bound_oneOne 1771).1 (whole (T := 1738) R (by decide) (by decide) (by decide) (fun q n h1 h2 => by omega) (by decide))

/-- With nothing known of the time in the bonus room: 1664 frames. -/
theorem whole_0 (R : RoomLeg 0) : Plan.CpuCleanBound 1664 :=
  (bound_oneOne 1664).1 (whole (T := 1631) R (by decide) (by decide) (by decide) (fun q n h1 h2 => by omega) (by decide))

#print axioms whole_111
end Smb.Level.Surface

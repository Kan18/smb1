import Smb.Level.Surface.WideSound
import Smb.Level.Surface.FairDeep
import Smb.Level.Surface.EightClass
import Smb.Level.Surface.EightWay
import Smb.Level.Surface.BedCellsRun

/-!
# What is carried from the exit pipe to the node of pixel 3155

`ShortAt.known`: small Mario at the node (`ShortAt`), at pixel 3135 or more and before charge 1416, is `Known`; `start_eight` in `WideNode` goes on from there. What is carried from the
exit pipe is `Under Z` (`under_counted`): the enemies, `Sound`, the speed cells, the map, and a class `Z`.

`Z` is what is missing. It is a hypothesis here, `Carry Z P`: `Z` holds at the exit pipe, one frame keeps it, and it says `P`. The steps may use all that is known of him (`Known`), so each
`Z` can be proved by itself and be as strong as its own step needs; `Carry.and` puts two together. `Posed` is the sum of the four:

* `Footing`: `Grounded` on the screen, and `$B5` at most 1.
* `Inside`: from 4 to 236 pixels right of the screen's left edge.
* `Sky`: less than 248 pixels above the screen.
* `Flat`: `Soon.Fit` from pixel 3040 on.

`Tardy`: `Inside` is not true of every Mario on the way, as he can walk back to the screen's left edge. So a Mario who cannot be at pixel 3132.5 at frame 1262 any more is let go; the steps of
`Carry` never see him. At the node he need not be on the screen: a late jump off the stairs is above it at pixel 3143.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Smb.Level.Surface.Soon
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Room (Risen)
open Smb.Level.Surface.Steer (Eight Fit8)

/-! ## Too far back -/

/-- At 640/256 pixels a frame he is below pixel 3132.5 at frame 1262. -/
def Tardy (n : Nat) (_ : X) (p : Nat) : Prop := p + 640 * (1262 - n) < 801280

theorem tardy : Runner 3155 1262 Tardy where
  move {n x p x' p'} hn h s := by
    obtain ⟨d, _, hp, hd⟩ := s.succ
    unfold Tardy at *; omega
  short _ h := by unfold Tardy at h; omega
  slow h := by unfold Tardy at h; omega

variable {F : Nat → X → Nat → Prop} {n k q : Nat} {c c' : Plan.Core} {r : Ram}

/-- One frame that keeps him in normal control. -/
theorem stage_on (R : Runner 3155 1262 F) (hn : n < 1262) (s : Stage F n c) (e8 : c.p.ram 0x0E = 8) (t : Tick oneOne c 1 c') (e8' : c'.p.ram 0x0E = 8) : Stage F (n + 1) c' := by
  rcases ((s.next walk_checks near_checks R (by decide) hn (by rintro (e | e) <;> rw [e8] at e <;> cases e)).2 1 c' t).2 with ⟨_, s'⟩ | f | f
  · exact s'
  · have := f.engine; rw [e8'] at this; cases this
  · have := f.engine; rw [e8'] at this; cases this

theorem tardy_place (s : Stage Tardy 1262 c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram < 801280 := by
  rcases s.phase_of.unjolted e8 with u | u
  · have := u.run _ (.inl rfl); unfold Tardy at this; omega
  · have := u.run _ (.inl rfl); unfold Behind58 at this; omega

/-! ## What is missing -/

/-- From pixel 3040 on he rises near the floor only behind a jump off it, and from pixel 3150 on his state is `From`. -/
def Flat (r : Ram) : Prop := 3040 * 256 ≤ placeR r → Soon.Fit r
def Footing (r : Ram) : Prop := (r 0xB5 = 1 → Grounded r) ∧ r 0xB5 ≤ 1
def Sky (r : Ram) : Prop := r 0xB5 = 0 → 9 ≤ r 0xCE

/-- **What is not proved yet of him between two frames.** -/
structure Posed (r : Ram) : Prop where
  footing : Footing r
  inside : Inside r
  sky : Sky r
  flat : Flat r

theorem Posed.poised (h : Posed r) (a : Falling.Airy r) : Poised r := ⟨a, h.footing.2, h.footing.1, fun _ => h.inside⟩

/-- **What is known of him** `k` frames that were not paused behind the exit pipe, small and in normal control. -/
structure Known (k q : Nat) (c : Plan.Core) : Prop where
  stage : Stage Approach (1031 + k) c
  settled : Stage Settled (1031 + k) c
  does : c.p.ram 0x0E = 8
  small : c.p.ram 0x756 = 0
  roamed : ∃ n, n ≤ 400 ∧ Roamed 1015 n q c
  sound : Falling.Sound c.p.ram
  posed : Posed c.p.ram
  mapping : Mapping c.p.ram
  /-- He can still be at pixel 3132.5 at frame 1262. -/
  near : 801280 ≤ pace c.p.ram + 640 * (231 - k)

/-- **`Z` is carried from the exit pipe, and says `P`.** Its steps start from a state that is `Known` and end in normal control, small, and not too far back. -/
structure Carry (Z : Nat → Smb.Level.Cls) (P : Ram → Prop) : Prop where
  start : ∀ {q c}, 1015 ≤ q → Risen c → Z 0 q c
  stay : ∀ {k q c c'}, k < 231 → Known k q c → Z k q c → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → c'.p.ram 0x0E = 8 → c'.p.ram 0x756 = 0 →
    801280 ≤ pace c'.p.ram + 640 * (231 - k) → Z k (q + 1) c'
  next : ∀ {k q c c'}, k < 231 → Known k q c → Z k q c → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 + 1 → c'.p.ram 0x0E = 8 → c'.p.ram 0x756 = 0 →
    801280 ≤ pace c'.p.ram + 640 * (231 - (k + 1)) → Z (k + 1) (q + 1) c'
  says : ∀ {k q c}, Z k q c → P c.p.ram

theorem Carry.and {Z W : Nat → Smb.Level.Cls} {P Q : Ram → Prop} (h : Carry Z P) (g : Carry W Q) : Carry (fun k q c => Z k q c ∧ W k q c) fun r => P r ∧ Q r where
  start a b := ⟨h.start a b, g.start a b⟩
  stay a b z t e e8 s l := ⟨h.stay a b z.1 t e e8 s l, g.stay a b z.2 t e e8 s l⟩
  next a b z t e e8 s l := ⟨h.next a b z.1 t e e8 s l, g.next a b z.2 t e e8 s l⟩
  says z := ⟨h.says z.1, g.says z.2⟩

/-- What is carried says as well whatever follows. -/
theorem Carry.weaken {Z : Nat → Smb.Level.Cls} {P Q : Ram → Prop} (h : Carry Z P) (i : ∀ r, P r → Q r) : Carry Z Q := { h with says := fun z => i _ (h.says z) }

/-- **The four together.** -/
theorem posed_carry {A B C D : Nat → Smb.Level.Cls} (a : Carry A Footing) (b : Carry B Inside) (c : Carry C Sky) (d : Carry D Flat) :
    Carry (fun k q x => (A k q x ∧ B k q x) ∧ C k q x ∧ D k q x) Posed :=
  let e := (a.and b).and (c.and d)
  { e with says := fun z => have p := e.says z; ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ }

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_posed : ([(0x1D, 0), (0xCE, 0x90), (0x416, 0), (0xB5, 1)] : List (UInt16 × UInt8)).all (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

/-- At the exit pipe all four hold. -/
theorem risen_posed (h : Risen c) : Posed c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x1D, 0), (0xCE, 0x90), (0x416, 0), (0xB5, 1)] : List (UInt16 × UInt8))) : c.p.ram a = v :=
    h.fits.byte (List.all_eq_true.1 arrival_posed (a, v) m)
  have p : (airOf c.p.ram).p = 0x9000 := by
    show cat _ _ = _; rw [w (a := 0xCE) (v := 0x90) (by simp), w (a := 0x416) (v := 0) (by simp)]; decide
  have b : c.p.ram 0xB5 = 1 := w (by simp)
  refine ⟨⟨fun _ => ⟨fun _ => by rw [p]; decide, fun _ => by rw [p]; decide⟩, by rw [b]; decide⟩, ?_, fun e => absurd (b.symm.trans e) (by decide), fun e => ?_⟩
  · simp only [Inside, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide)]
    decide
  · unfold placeR at e
    rw [h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide)] at e
    have := (c.p.ram 0x400).toNat_lt
    simp only [show (0x0A : UInt8).toNat = 10 from rfl, show (0x38 : UInt8).toNat = 56 from rfl] at e
    omega

/-! ## Carried -/

/-- **What is carried by the count**: the enemies and `Sound`, the speed cells, and for a small Mario in normal control before charge 1416 who is not too far back, `Z` and the map. -/
def Under (Z : Nat → Smb.Level.Cls) (k q : Nat) (c : Plan.Core) : Prop :=
  (Falling.Airborne q c ∧ Tidy k q c) ∧ (c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 → 1416 ≤ q ∨ Stage Tardy (1031 + k) c ∨ (Z k q c ∧ Mapping c.p.ram))

variable {Z : Nat → Smb.Level.Cls}

theorem Under.known (C : Carry Z Posed) (h : Under Z k q c) (s : Stage Approach (1031 + k) c) (hq : q < 1416) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0)
    (near : 801280 ≤ pace c.p.ram + 640 * (231 - k)) (w : Z k q c ∧ Mapping c.p.ram) : Known k q c :=
  have a := h.1.1.sound hq e8
  ⟨s, h.1.2 e8 s, e8, z, a.2, a.1, C.says w.1, w.2, near⟩

/-- **`Under Z` is counted.** -/
theorem under_counted (C : Carry Z Posed) : Counted (Under Z) := by
  have base := (Falling.sound_carried_of Falling.run_checked).counted.and tidy_counted
  -- a state that is too far back
  have late {n : Nat} {c : Plan.Core} (s : Stage Approach n c) (h : pace c.p.ram + 640 * (1262 - n) < 801280) : Stage Tardy n c := s.swap fun _ _ => h
  have sort {k q : Nat} {c c' : Plan.Core} (hk : k < 231) (x : Under Z k q c) (s : Stage Approach (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x756 = 0)
      (t : Tick oneOne c 1 c') : 1416 ≤ q ∨ Stage Tardy (1031 + k) c ∨ (Known k q c ∧ Z k q c ∧ Mapping c'.p.ram) := by
    rcases x.2 e8 z with l | l | w
    · exact .inl l
    · exact .inr (.inl l)
    by_cases hq : 1416 ≤ q
    · exact .inl hq
    by_cases near : 801280 ≤ pace c.p.ram + 640 * (231 - k)
    · have K := x.known C s (by omega) e8 z near w
      exact .inr (.inr ⟨K, w.1, s.mapping hk e8 w.2 (K.posed.poised K.sound.aloft.toAiry) _ _ t⟩)
    · exact .inr (.inl (late s (by omega)))
  refine ⟨fun a l b z => ⟨base.start a l b z, fun _ _ => .inr (.inr ⟨C.start a b, b.mapping⟩)⟩, fun {k q c c'} hk x s e8 z t h9 => ⟨base.stay hk x.1 s e8 z t h9, fun e8' z' => ?_⟩,
    fun {k q c c'} hk x s e8 z t h9 => ⟨base.next hk x.1 s e8 z t h9, fun e8' z' => ?_⟩⟩
  · rcases sort hk x s e8 z t with l | l | ⟨K, w, m⟩
    · exact .inl (by omega)
    · exact .inr (.inl (l.paused walk_checks near_checks tardy (by decide) (show 1031 + k < 1262 by omega) e8 t h9))
    by_cases near : 801280 ≤ pace c'.p.ram + 640 * (231 - k)
    · exact .inr (.inr ⟨C.stay hk K w t h9 e8' z' near, m⟩)
    · exact .inr (.inl (late (s.paused walk_checks near_checks approaching (by decide) (by omega) e8 t h9) (by omega)))
  · rcases sort hk x s e8 z t with l | l | ⟨K, w, m⟩
    · exact .inl (by omega)
    · exact .inr (.inl (stage_on tardy (show 1031 + k < 1262 by omega) l e8 t e8'))
    by_cases near : 801280 ≤ pace c'.p.ram + 640 * (231 - (k + 1))
    · exact .inr (.inr ⟨C.next hk K w t h9 e8' z' near, m⟩)
    · exact .inr (.inl (late (stage_on approaching (show 1031 + k < 1262 by omega) s e8 t e8') (show pace c'.p.ram + 640 * (1262 - (1031 + k + 1)) < 801280 by omega)))

/-! ## At the node -/

variable {Y : Smb.Level.Cls}

/-- **At pixel 3155, 3132.5 or more, before charge 1416, he is `Known`**, with `Z`. -/
theorem ShortAt.known (C : Carry Z Posed) (h : ShortAt Y (Under Z) q c) (fast : 801280 ≤ pace c.p.ram) (hq : q < 1416) : Known 231 q c ∧ Z 231 q c := by
  obtain ⟨⟨s1, s, _⟩, _, u⟩ := h
  have ca := (short_nearing (X := fun _ _ => True) ⟨s1, s, trivial⟩).2.calm
  rcases u.2 ca.engine ca.small with l | l | w
  · omega
  · have := tardy_place l ca.engine; omega
  · exact ⟨u.known C s hq ca.engine ca.small (by omega) w, w.1⟩

private theorem left_c (a : HC) (i : 4 ≤ a.D ∧ a.D ≤ 236) (p : 3089 ≤ a.P) : 1 ≤ a.L := by
  simp only [HC.D] at i; generalize a.P = p at *; generalize a.L = l at *; bv_decide

/-- From pixel 3089 on, in the numbers of `Mapping.there`. -/
theorem place_right (i : Inside r) (h : 3089 * 256 ≤ placeR r) : 3089 ≤ place r ∧ 0 < Scroll.screen r := by
  have p : 3089 ≤ place r := by
    show 3089 ≤ (Smb.Bound.SpeedLink.pos16 (r 0x6D) (r 0x86)).toNat
    have := page_nat (r 0x6D) (r 0x86)
    have := (r 0x400).toNat_lt
    unfold placeR at h; unfold Smb.Bound.SpeedLink.pos16; omega
  refine ⟨p, ?_⟩
  rw [screen_left]
  exact UInt16.le_iff_toNat_le.1 (left_c (hc r) i (UInt16.le_iff_toNat_le.2 p))

theorem late_cells : (gAt late.G 0x754).sub (.set [0, 1]) = true ∧ (gAt late.G 0x716).sub (.set [0]) = true := by native_decide
theorem late_small (m : late.Mem r) : r 0x754 ≤ 1 := by
  have : r 0x754 = 0 ∨ r 0x754 = 1 := by simpa [VS.mem] using VS.sub_sound late_cells.1 (m.glob 0x754)
  rcases this with e | e <;> rw [e] <;> decide
theorem late_live (m : late.Mem r) : r 0x716 = 0 := by simpa [VS.mem] using VS.sub_sound late_cells.2 (m.glob 0x716)

#print axioms risen_posed
#print axioms under_counted
end Smb.Level.Surface.Wide

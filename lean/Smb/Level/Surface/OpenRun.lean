import Smb.Level.Surface.OpenHolds
import Smb.Level.Surface.OpenSoonGate
import Smb.Level.Surface.OpenSoonHead
import Smb.Level.Surface.OpenSoonTail
import Smb.Level.Surface.OpenLastGate
import Smb.Level.Surface.OpenLastHead
import Smb.Level.Surface.OpenLastTail
import Smb.Level.Surface.EightClass
import Smb.Level.Surface.WideStart

/-!
# Rows 0 to 7 are carried from the exit pipe to the pole, and over the frames by it

* `Openly.frame`: a tick from normal control, at pixel 2882 to 3170.5, keeps `Openly`, however it ends; he may touch the pole. `Openly.next`: it keeps the loader in time too.
* `Opened.frame`, `Opened.next`: a tick on the way keeps `Opened`, and the loader in time.
* `opened_carry`: `Opened` as a class of `Wide.Carry`.
* `Openly.pole`: rows 0 to 9 by the pole, `Shaft` and `Straight`. `Known.pole`: on the way, from pixel 3120 on.
* `Steer.Eight.openly`: over the 8 frames by the pole.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Soon Stride
open Smb.Bound.SpeedLink (HC hc speedOk)

/-- **What is asked of him before a frame.** -/
structure Ambles (r : Ram) : Prop where
  poised : Poised r
  hale : Hale r
  world : (hc r).L < 0xFF00
  inside : Inside r
  does : r 0x0E = 8
  free : r 0x747 = 0
  size : r 0x70B = 0

variable {c : Plan.Core} {r : Ram}

namespace Open
theorem soon_checks : soonEasy.Checks := ⟨soon_start, ⟨_, soon_gate⟩, ⟨_, soon_head⟩, ⟨_, soon_tail⟩, by native_decide, by native_decide⟩
theorem last_checks : lastEasy.Checks := ⟨last_start, ⟨_, last_gate⟩, ⟨_, last_head⟩, ⟨_, last_tail⟩, by native_decide, by native_decide⟩
theorem land_ok : (gAt last.G 0x74E).sub (.set [1]) = true := by native_decide

theorem land (m : last.Mem r) : r 0x74E ≠ 0 := by
  have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound land_ok (m.glob 0x74E)
  rw [this]; decide

/-- Behind his routine he is at most 640 subpixels from where he was. -/
theorem place_moved (h : Ambles r) {x y : Ram} (dl : Delayed r x) (st : Play.Stepped x y) : placeR r ≤ placeR y + 640 ∧ placeR y ≤ placeR r + 640 := by
  have k (a : UInt16) (ha : a ∈ [0x6D, 0x86, 0x400, 0x71A, 0x71C]) : x a = r a := dl a (by revert a; decide) (by revert a; decide)
  have eL : (hc x).L = (hc r).L := by simp only [HC.L, hc, k 0x71A (by decide), k 0x71C (by decide)]
  have eD : (hc x).D = (hc r).D := by simp only [HC.D, HC.L, HC.P, hc, k 0x71A (by decide), k 0x71C (by decide), k 0x6D (by decide), k 0x86 (by decide)]
  have S := Easy.steer h.hale h.size dl
  have pl := (place_move st.dry.spring S.speed S.edge (by rw [eL]; exact h.world) (by unfold Inside; rw [eD]; exact h.inside)).2.1
  have ag := st.agree (steady st.dry S)
  have p' : placeR y = placeR (moveRam x) := Steer.place_same fun i hi => ag i (path_mcell i hi)
  have b := (sv_16 _ (Stride.speed_ok (r := x) S.speed)).2.1
  have p0 : placeR x = placeR r := by unfold placeR; rw [k 0x6D (by decide), k 0x86 (by decide), k 0x400 (by decide)]
  omega

theorem in_places {y : Ram} (lo : 2879 * 256 ≤ placeR y) (hi : placeR y < 3175 * 256) : ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have h1 := (y 0x86).toNat_lt
  have h2 := (y 0x400).toNat_lt
  unfold placeR at lo hi
  have key (p a b : UInt8) (hb : (p, a, b) ∈ places) (e : (y 0x6D).toNat = p.toNat) (l1 : a.toNat ≤ (y 0x86).toNat) (l2 : (y 0x86).toNat ≤ b.toNat) :
      ∃ l ∈ bandsOf places, ∀ d ∈ l, d.2.mem (y d.1) = true := by
    refine ⟨_, List.mem_map.2 ⟨_, hb, rfl⟩, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · have : y 0x6D = p := UInt8.toNat_inj.1 e
      simp [VS.mem, this]
    · exact mem_bytes.2 (within_iff.2 ⟨l1, l2⟩)
  by_cases p : (y 0x6D).toNat = 11
  · by_cases q : (y 0x86).toNat ≤ 0xDF
    · exact key 0xB 0x3F 0xDF (by simp [places]) p (show 63 ≤ _ by omega) q
    · exact key 0xB 0xE0 0xFF (by simp [places]) p (show 224 ≤ _ by omega) (show _ ≤ 255 by omega)
  · exact key 0xC 0 0x66 (by simp [places]) (show _ = 12 by omega) (Nat.zero_le _) (show _ ≤ 102 by omega)
end Open

open Open in
/-- **One tick by the pole, or near it.** -/
theorem Openly.next (he : Entry last.Between c) (d : Openly c.p.ram) (h : Ambles c.p.ram) (lo : 2882 * 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram ≤ 811648) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Openly c'.p.ram ∧ (Keel 0 c.p.ram → Keel 0 c'.p.ram) := by
  have w : Scroll.screen c.p.ram < 0xFF00 := by rw [screen_left]; exact UInt16.lt_iff_toNat_lt.1 h.world
  have scr : Scroll.screen c.p.ram ≤ 3171 := by
    by_cases z : 0 < Scroll.screen c.p.ram
    · have a := (shown_right h.hale.firm.shown z w).1
      have b := place_split c.p.ram
      unfold placeR at hi
      omega
    · omega
  have T : Truck True openLast.listEnd 3555 0 3171 c.p.ram :=
    ⟨fun _ => ⟨by rw [last_end.1]; exact d.opened.fin, by have := d.lead; unfold Lead at this; omega⟩, fun _ => d.lead, Nat.zero_le _, scr⟩
  have up := h.poised.ahead h.hale h.does h.size (land he.ram.mem) h.world
  have x := last_checks.frame (Bed.sheet_entry sheet_last he d.sheet) h.hale h.does h.free h.size T (by decide) (by rw [last_end.2]; decide)
    (fun x t => Bed.tail_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) fun x y dl st => by
      obtain ⟨l, hl, kl⟩ := up x y dl st
      have p := place_moved h dl st
      obtain ⟨u, hu, ku⟩ := in_places (y := y) (by omega) (by omega)
      exact ⟨l ++ u, List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l, hl, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (kl z) (ku z)⟩
  rw [Open.last_spec] at x
  intro m c' t
  obtain ⟨m1, a, T', k⟩ := x m c' t
  have s := ((Bed.sheet_mem sheet_last).1 a).2
  exact ⟨m1, ⟨s, T'.lead trivial⟩, k last_end.1 (over_of last_placed (by decide) s)⟩

theorem Openly.frame (he : Entry last.Between c) (d : Openly c.p.ram) (h : Ambles c.p.ram) (lo : 2882 * 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram ≤ 811648) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Openly c'.p.ram := fun m c' t => ⟨(d.next he h lo hi m c' t).1, (d.next he h lo hi m c' t).2.1⟩

open Open in
/-- **One tick on the way**, for a Mario of any size: `Opened`, and the loader in time, however it ends. -/
theorem Opened.next (he : Entry last.Between c) (d : Opened c.p.ram) (g : Keel 0 c.p.ram) (h : Ambles c.p.ram) (hi : placeR c.p.ram ≤ 811648) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram ∧ Keel 0 c'.p.ram := by
  have gap := g.gap
  have w : Scroll.screen c.p.ram < 0xFF00 := by rw [screen_left]; exact UInt16.lt_iff_toNat_lt.1 h.world
  rcases d.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · have T : Truck True openSoon.listEnd 3263 0 2879 c.p.ram :=
      ⟨fun _ => ⟨by rw [soon_end.1]; exact d.fin, far⟩, fun _ => Nat.le_of_eq gap, Nat.zero_le _, by omega⟩
    have x := soon_checks.frame (Bed.sheet_entry sheet_soon he s) h.hale h.does h.free h.size T (by decide) (by rw [soon_end.2]; decide)
      (fun x t => Map.short_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) (h.poised.ahead h.hale h.does h.size (land he.ram.mem) h.world)
    rw [soon_spec] at x
    intro m c' t
    obtain ⟨m1, a, _, k⟩ := x m c' t
    have s := ((Bed.sheet_mem sheet_soon).1 a).2
    exact ⟨m1, .inl s, k soon_end.1 (over_of soon_placed (by decide) s) g⟩
  · have lo : 2882 * 256 ≤ placeR c.p.ram := by
      have e := pace_place h.inside h.world
      have i := h.inside.1; have i2 : (hc c.p.ram).D.toNat ≤ 236 := UInt16.le_iff_toNat_le.1 h.inside.2
      have a := (shown_right h.hale.firm.shown (by omega) w).1
      have b := place_split c.p.ram
      have q : (4 : Nat) ≤ (hc c.p.ram).D.toNat := UInt16.le_iff_toNat_le.1 i
      have k : (hc c.p.ram).D.toNat = (place c.p.ram + 65536 - Scroll.screen c.p.ram) % 65536 := by
        rw [screen_left]; show ((hc c.p.ram).P - (hc c.p.ram).L).toNat = _
        rw [UInt16.toNat_sub]; show _ = ((hc c.p.ram).P.toNat + 65536 - _) % 65536; congr 1; have := (hc c.p.ram).L.toNat_lt; omega
      have pl : place c.p.ram < 65536 := (hc c.p.ram).P.toNat_lt
      unfold placeR; omega
    have x := Openly.next he ⟨s, Nat.le_of_eq gap⟩ h lo hi
    exact fun m c' t => ⟨(x m c' t).1, (x m c' t).2.1.opened, (x m c' t).2.2 g⟩

theorem Opened.frame (he : Entry last.Between c) (d : Opened c.p.ram) (g : Keel 0 c.p.ram) (h : Ambles c.p.ram) (hi : placeR c.p.ram ≤ 811648) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram := fun m c' t => ⟨(d.next he g h hi m c' t).1, (d.next he g h hi m c' t).2.1⟩

namespace Open
theorem shaft_in : ∀ a : UInt16, shaft a = true →
    a ∈ cleared ∨ (footing a = true ∧ (poleMap a = 0 ∨ (a &&& 0xF = 6 ∧ (poleMap a = 0x24 ∨ poleMap a = 0x25)))) := by
  have : ∀ n < 65536, (!shaft n.toUInt16 || cleared.contains n.toUInt16 ||
      (footing n.toUInt16 && (poleMap n.toUInt16 == 0 || (n.toUInt16 &&& 0xF == 6 && (poleMap n.toUInt16 == 0x24 || poleMap n.toUInt16 == 0x25))))) = true := by native_decide
  intro a h
  have t := this a.toNat a.toNat_lt
  simpa [h] using t
end Open

/-- **Rows 0 to 9 by the pole**: nothing but the pole, and that in its column only. -/
theorem Openly.pole (d : Openly r) : Shaft r ∧ Straight r := by
  have k (a) (h : shaft a = true) : Bare (r a) ∧ (a &&& 0xF ≠ 6 → r a = 0) := by
    rcases Open.shaft_in a h with m | ⟨f, e⟩
    · exact d.opened.clear m
    · rw [d.base a f]
      rcases e with e | ⟨e6, e | e⟩
      · exact ⟨.inl e, fun _ => e⟩
      · exact ⟨.inr (.inl e), fun x => absurd e6 x⟩
      · exact ⟨.inr (.inr e), fun x => absurd e6 x⟩
  exact ⟨fun a h => (k a h).1, fun a h => (k a h).2⟩
#print axioms Openly.pole

namespace Wide
/-- What is known on the way is enough. -/
theorem Known.ambles {k q : Nat} (K : Known k q c) (hk : k ≤ 231) : Ambles c.p.ram ∧ placeR c.p.ram ≤ 811648 := by
  have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
  have pl : pace c.p.ram < 3155 * 256 := by
    rcases K.stage.phase_of.unjolted K.does with u | u
    · exact approaching.short (by omega) (u.run _ (.inl rfl))
    · exact (behind58 (N := 1262) (by decide)).short (by omega) (u.run _ (.inl rfl))
  have scr : Scroll.screen c.p.ram < 3155 := by have := screen_pace c.p.ram; omega
  have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact Nat.lt_trans scr (by decide))
  have e := pace_place K.posed.inside world
  exact ⟨⟨K.posed.poised K.sound.aloft.toAiry, hale, world, K.posed.inside, K.does, K.sound.play.freeze, K.sound.play.size⟩, by omega⟩

theorem Known.opened {k q : Nat} {c' : Plan.Core} (K : Known k q c) (hk : k ≤ 231) (d : Opened c.p.ram) (t : Tick oneOne c 1 c') : Opened c'.p.ram := by
  obtain ⟨n, _, R⟩ := K.roamed
  obtain ⟨a, p⟩ := K.ambles hk
  exact (d.frame (Entry.widen late_last R.entry) K.mapping.charts.timely.keel a p 1 c' t).2

/-- **`Opened` is carried from the exit pipe to the node.** -/
theorem opened_carry : Carry (fun _ _ c => Opened c.p.ram) Opened where
  start _ h := h.opened
  stay hk K z t _ _ _ _ := K.opened (by omega) z t
  next hk K z t _ _ _ _ := K.opened (by omega) z t
  says z := z

/-- **From pixel 3120 on**, up to the node. -/
theorem Known.openly {k q : Nat} (hk : k ≤ 231) (K : Known k q c) (d : Opened c.p.ram) (p : 3120 * 256 ≤ placeR c.p.ram) : Openly c.p.ram := by
  have a := (K.ambles hk).1
  have w : Scroll.screen c.p.ram < 0xFF00 := by rw [screen_left]; exact UInt16.lt_iff_toNat_lt.1 a.world
  have r := place_right a.inside (by omega)
  have s := (shown_right a.hale.firm.shown r.2 w).2
  have b := place_split c.p.ram
  have o := (c.p.ram 0x400).toNat_lt
  unfold placeR at p
  exact d.late K.mapping.charts.timely.keel (by omega)

/-- **What the frames by the pole ask of rows 0 to 9**, from `Opened`. -/
theorem Known.pole {k q : Nat} (hk : k ≤ 231) (K : Known k q c) (d : Opened c.p.ram) (p : 3120 * 256 ≤ placeR c.p.ram) : Shaft c.p.ram ∧ Straight c.p.ram :=
  (K.openly hk d p).pole

#print axioms opened_carry
#print axioms Known.openly
end Wide

namespace Steer
variable {n k : Nat}

/-- **One tick in the 8 frames by the pole.** -/
theorem Eight.openly (hk : k < 8) (h : Eight k n c) (f : Fit8 c.p.ram) (d : Openly c.p.ram) : ∀ m c', Tick oneOne c m c' → Openly c'.p.ram := by
  have en := Entry.widen late_last h.entry
  have a : Ambles c.p.ram := {
    poised := ⟨f.airy, f.page, f.grounded, fun _ => f.inside⟩
    hale := ⟨⟨f.edge, by
      obtain ⟨h1, h2⟩ := f.inside
      unfold shown; generalize (hc c.p.ram).D = x at *; bv_decide, f.speed, ⟨f.airy.speed, f.state⟩⟩, by
      have t : (gAt last.G 0x6FF).sub (.set [0, 1, 2, 3, 0xFD, 0xFE, 0xFF]) = true := by native_decide
      have := VS.sub_sound t (en.ram.mem.glob 0x6FF)
      simp only [VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
      unfold stale
      rcases this with e | e | e | e | e | e | e <;> rw [e] <;> decide⟩
    world := f.world
    inside := f.inside
    does := h.does
    free := h.free
    size := h.size }
  have lo := h.low
  have hi := h.high
  exact fun m c' t => (d.frame en a (by omega) (by omega) m c' t).2

#print axioms Eight.openly
end Steer
end Smb.Level.Surface

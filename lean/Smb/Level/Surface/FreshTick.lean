import Smb.Level.Surface.FreshStep
import Smb.Level.Surface.FreshKeep

/-!
# A Mario who has not jumped, through one tick

`fresh_tick`: `Drifting` for whoever has not jumped (`Fresh`) is there again behind a tick of normal control, for every size, anywhere on the screen left of pixel 3184.5, with the wall that lets him
slip through the stairs, a stomp anywhere, and the pole's block. `Drifting.brisk`: so he is `Brisk` by the pole. `Drifting.starts`: it holds at the exit pipe.
-/

/-! ## The numbers of 1-1 -/

/-- Pixel 2870: from here on `Arc` says more than `High`. -/
local notation "hills" => 734720
/-- Pixel 3143.5: from here on he falls fast. -/
local notation "fall_" => 804736
/-- Pixel 3184.5. -/
local notation "end_" => 815232

namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Airy)
set_option maxRecDepth 12000

variable {n : Nat} {r r' : Ram} {c c' : Plan.Core}

/-- Behind the frame, if he is still in normal control. -/
inductive Fares (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a)
  | goes (on : Arc (n + 1) r' → Rove r' → (r' 0x1D = 0 → fast r' = 0) → Tall r' → Steer.Fresh r' → Drifting (n + 1) r')

/-- The frame leaves these cells of the map alone. -/
theorem lintel_kept : ∀ d ∈ lintelMap, d.1 ∈ wideCells := by native_decide

theorem fresh_body (hn : n ≤ 401) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram) (O : Cleared c.p.ram) (gr : 802176 ≤ placeR c.p.ram → Ground c.p.ram)
    (Li : Lintel c.p.ram) (hi : placeR c.p.ram < end_) (D : Drifting n c.p.ram) :
    Thru late.spec [] c (late.Ran (fun r r' => r' 0x0E = 8 → High r' → Fares n r r') c.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  refine (stride_unseen wide_follows h hf h2 m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl, un⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ _ => .paused k.same⟩
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c1.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  have hl' := HillsBy.moved hl (fun a ha => kl a (List.mem_append_left _ ha)) mo.1 mo.2
  have V8 (a : 778240 ≤ placeR c1.p.ram) (b : placeR c1.p.ram < 802816) : Vacant c1.p.ram := O.vacant gr (fun a ha => kl a (List.mem_append_right _ ha)) mo.1 mo.2 a (by omega)
  obtain ⟨R, K⟩ := rises_wide x f.toFitW m e8 A.high
  have page := f.low_page m x.steered.same e8 x.moved
  have Li' : Lintel c1.p.ram := fun d hd => by rw [kl d.1 (lintel_kept d hd)]; exact Li d hd
  have one := went_by (by omega) x (fun sc e8 b far => clear_wide f.toFitW m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) S.quiet H un (by omega) (by omega)
  have fin {r' e : Ram} (G : Went n c1.p.ram e r') (F : Sparse c1.p.ram → Rests c1.p.ram r')
      (B : ¬ Sparse c1.p.ram → Under c1.p.ram → Unlifted c1.p.ram r') (K' : High r') : Fares n c.p.ram r' := by
    have hp : placeR r' ≤ placeR c.p.ram + 640 ∨ Rimmed c.p.ram r' := by
      refine f.gain m z x.steered x.moved ?_
      unfold Pushes; rw [show placeR r' = placeR e from place_drift G.drift]; exact G.push
    exact .goes fun A' V' row' T F1 => drift_step D R F1 K' A' hn row' page V' G F (rim_slide hp) mo.1 (by omega) T B
  by_cases F : Sparse c1.p.ram
  · refine Thru.drop ((one.both (rests (by omega) x (f.site m z x.steered x.moved e8) m S.quiet H hl' V8 F page fun a b => K.stands b a) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono ?_)
    rintro c' ⟨R, _, sk⟩
    exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun _ => sk k) (fun a => absurd F a) K'⟩
  by_cases U : Under c1.p.ram
  · refine Thru.drop ((one.both (lintel_run (by omega) x m S.quiet H Li' U) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono ?_)
    rintro c' ⟨R, _, l⟩
    exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun x => absurd x F) (fun _ _ => l k) K'⟩
  · exact Thru.drop (one.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun x => absurd x F) (fun _ a => absurd a U) K'⟩)

/-- Nobody is both. -/
theorem fresh_not_jumped (h : Steer.Fresh r) : ¬ Jumped r := by
  obtain ⟨a, b⟩ := h
  unfold Jumped
  rcases b with b | b <;> rw [a, b] <;> decide

/-- `$1D`, his height, his speed, the gravities and his place. -/
theorem Drifting.same (h : Drifting n r) (k : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x6D, 0x86, 0x400] : List UInt16), r' i = r i) : Drifting n r' := by
  have dd : drop r' = drop r := drop_same fun i hi => k i (by revert i; decide)
  have ff : fast r' = fast r := fast_same (k _ (by decide)) (k _ (by decide))
  have pp : placeR r' = placeR r := by unfold placeR; rw [k 0x6D (by decide), k 0x86 (by decide), k 0x400 (by decide)]
  have ab {a : Start} {m : Nat} (B : Above a m r) : Above a m r' := ⟨by rw [dd]; exact B.t, by rw [ff]; exact B.w, by rw [ff, k 0x709 (by decide)]; exact B.g, by rw [k 0x70A (by decide)]; exact B.d⟩
  refine ⟨by rw [ff]; exact h.slow, fun u => (h.quick (by rw [← ff]; exact u)).imp fun _ => ab, fun far => ?_⟩
  unfold Set_; rw [k 0x1D (by decide), dd, pp]
  refine (h.rest (by rw [← pp]; exact far)).imp id fun ⟨a, j, m, B, l⟩ => ⟨a, j, m, ab B, by rw [pp]; exact l⟩

/-- **One tick keeps `Drifting` for whoever has not jumped**, for every size, any pad, a stomp or not, anywhere on the screen left of pixel 3184.5. -/
theorem fresh_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram) (O : Cleared c.p.ram)
    (gr : 802176 ≤ placeR c.p.ram → Ground c.p.ram) (Li : Lintel c.p.ram) (hi : placeR c.p.ram < end_) (P : Pulled c.p.ram) (D : Steer.Fresh c.p.ram → Drifting n c.p.ram) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Rove c'.p.ram → Airy c'.p.ram → Tall c'.p.ram → Steer.Fresh c'.p.ram →
      Steer.Fresh c.p.ram ∧ ((∀ a ∈ all, c'.p.ram a = c.p.ram a) ∧ Drifting n c'.p.ram ∨ Drifting (n + 1) c'.p.ram) := by
  intro m c' t e8 V' Ai T F1
  have F0 : Steer.Fresh c.p.ram := P.resolve_left fun j => fresh_not_jumped F1 ((pulled_tick (by omega) E S H m c' t e8).jumped j)
  have D := D F0
  have K' := High.frame Falling.run_checked (by omega) E S H f.page A.high m c' t e8
  have W := ((late_tick E fun d h hf e => fresh_body hn h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) (by rw [e]; exact S) (by rw [e]; exact f) (by rw [e]; exact H)
    (by rw [e]; exact A) (by rw [e]; exact hl) (by rw [e]; exact O) (by rw [e]; exact gr) (by rw [e]; exact Li) (by rw [e]; exact hi) (by rw [e]; exact D)).2 m c' t).2.ram.2 e8 K'
  refine ⟨F0, ?_⟩
  cases W with
  | paused same => exact .inl ⟨same, D.same fun i hi => same i (all_cell (by revert i; decide))⟩
  | goes on =>
    refine .inr (on ?_ V' (fun z => ?_) T F1)
    · cases edge_arc_tick (by omega) E S f H A hl hi m c' t e8 with
      | paused same => exact (A.same fun i hi => same i (all_cell (by revert i; decide))).wait
      | goes A' _ _ => exact A'
    · show signed (airOf c'.p.ram).w = 0
      rw [(Ai.row z).2]; rfl

/-- **`Brisk`, as `rover_past` asks for it**, from pixel 3143.5 on. -/
theorem Drifting.brisk (D : Drifting n r) (hn : n ≤ 402) (V : Rove r) (Ai : Airy r) (lo : fall_ ≤ placeR r) (one : r 0xB5 = 1) : Brisk (footOf r) := by
  rcases D.falls hn lo with ⟨z, _⟩ | ⟨z, w⟩
  · exact ⟨fun _ k => absurd z k, fun _ k => absurd z k⟩
  have L := (V.inv one Ai (by omega)).2
  have key (dn : (airOf r).w < 0x8000) (p : 0xA000 ≤ (airOf r).p) : few (airOf r) = true := by
    refine few_fast p ?_ (L.fair.below dn)
    have w : 1024 ≤ signed (airOf r).w := w
    rw [signed_dn dn] at w
    exact UInt16.le_iff_toNat_le.2 (by show 1024 ≤ _; omega)
  exact ⟨fun a b w p q => (few_brisk (key w (fall_top (L.fair.short w) w p q))).enters a b w p q, fun a b w p q => (few_brisk (key w (u16_a0 p))).inside a b w p q⟩

/-- **He stands where he may**: what a jump from there asks for. -/
theorem Drifting.nears (D : Drifting n r) (Ai : Airy r) (z : r 0x1D = 0) (lo : hills ≤ placeR r) : Steer.Nears r := by
  refine ⟨.inr z, fun _ _ => .inl (.stands z (Ai.row z).2), fun one _ _ _ deep => ?_⟩
  rcases D.rest lo with ⟨_, ⟨a, _⟩ | b⟩ | ⟨a, _⟩
  · left; omega
  · rw [drop_one one] at b
    exact (u16_absurd deep (UInt16.le_iff_toNat_le.2 (by show 0xB000 ≤ (cat _ _).toNat; omega))).elim
  · exact absurd z a

/-- **At the exit pipe**, or anywhere left of pixel 2870 without a stomp. -/
theorem Drifting.starts (w : -720 ≤ fast r) (p : placeR r < hills) : Drifting n r := ⟨by omega, fun k => by omega, fun k => by omega⟩

#print axioms fresh_tick
#print axioms Drifting.brisk
end Smb.Level.Surface.Arcs

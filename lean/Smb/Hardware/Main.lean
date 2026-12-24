import Smb.Hardware.Steps
import Smb.Boot.Proof

/-!
# `Hardware Boot.Start RegPc` from the NES hypotheses

`timed_of`: for any goal (`Smb.Level.Spec`) and any invariant of entry states that carries the
frames charged, the invariant `Inv.Inv` holds from the first handler entry of frame 32
(`start_inv`, from the boot theorem) to the end of the last frame (`loop`), and there the NES is
related to a `Mach` state with `bad` clear on which the event does not show (`Steps.final_pi`).
Frames 0 to 31 are the boot theorem's. `hardware_of` is the untimed statement of
`Plan.Interface` for World 1-1, derived from it.

`hardware`: the same with `Smb.Boot.boot` for the boot statement.
-/
namespace Smb.Hardware.Main
open Smb Smb.Plan Smb.Goal Smb.Level TapeSim Lem Glob Inv Steps

/-! ## The loop -/

theorem loop {S : Spec} {G : Nat → Plan.Core → Prop} {inputs Λ : List UInt8} {FW : Watch}
    (C : Ctx S G inputs.length) :
    ∀ n m fuel o, (inputs.length - m) * (NES.frameFuel + 1) + fuel ≤ n →
      Inv S G inputs Λ FW m fuel o → S.outN FW.nes = false ∧ FW.fault = false := by
  have hFF : NES.frameFuel = 100000 := rfl
  intro n
  induction n with
  | zero =>
    intro m fuel o hn hI
    have := hI.1.fuel1; omega
  | succ n ih =>
    intro m fuel o hn ⟨hg, hpi⟩
    cases hd : o.w.nes.frameDone
    · obtain ⟨f', rfl, hg', hpre, hcl⟩ := gl_step C.H hg hd
      exact ih m f' (ostep o) (by omega) ⟨hg', step_pi C hg.hi hg.reach hd hpre hcl hpi⟩
    · have hm := hg.hi
      by_cases hm1 : m + 1 < inputs.length
      · refine ih (m + 1) NES.frameFuel (startO inputs[m + 1] o) ?_ ⟨gl_frame hg hd hm1, frame_pi _ hd hpi⟩
        have e1 : inputs.length - m = (inputs.length - (m + 1)) + 1 := by omega
        have e2 : (inputs.length - m) * (NES.frameFuel + 1) =
            (inputs.length - (m + 1)) * (NES.frameFuel + 1) + (NES.frameFuel + 1) := by
          rw [e1, Nat.succ_mul]
        generalize (inputs.length - (m + 1)) * (NES.frameFuel + 1) = A at *
        generalize NES.frameFuel = F at *
        have := hg.fuel1
        omega
      · have hw := gl_end hg hd (by omega)
        obtain ⟨X, hr, hb, hl⟩ := final_pi C hm hpi
        rw [← hw]
        exact ⟨by rw [outN_eq S hr]; exact hl, fault_false hr hb⟩

/-! ## The observed run up to the first entry of frame 32 -/

def ostepN : Nat → Obs → Obs
  | 0, o => o
  | n + 1, o => ostepN n (ostep o)

theorem ostepN_nes (n : Nat) (o : Obs) : (ostepN n o).w.nes = Boot.stepN n o.w.nes := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => show (ostepN n (ostep o)).w.nes = _; rw [ih, nes_ostep]; rfl

theorem ostepN_w (n : Nat) (o : Obs) : (ostepN n o).w = Boot.WatchSim.wstepN n o.w := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => show (ostepN n (ostep o)).w = _; rw [ih, ostep_w]; rfl

theorem goO_split (k n : Nat) (o : Obs) (h : ∀ j, j < n → (Boot.stepN j o.w.nes).frameDone = false) :
    goO (k + n) o = goO k (ostepN n o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    show goO (k + n + 1) o = _
    simp only [goO, show (Boot.stepN 0 o.w.nes) = o.w.nes from rfl] at h0 ⊢
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    refine ih (ostep o) (fun j hj => ?_)
    rw [nes_ostep]; exact h (j + 1) (by omega)

theorem goO_wl (k : Nat) (o o' : Obs) (h : wl o = wl o') : wl (goO k o) = wl (goO k o') := by
  have hw : o.w = o'.w := congrArg WL.w h
  have hl : o.log = o'.log := congrArg WL.log h
  induction k generalizing o o' with
  | zero => simp only [goO, wl, hw, hl]
  | succ k ih =>
    simp only [goO, hw]
    split
    · exact h
    · refine ih _ _ ?_ ?_ ?_
      · rw [wl_ostep, wl_ostep, h]
      · rw [ostep_w, ostep_w, hw]
      · have e1 := congrArg WL.log (wl_ostep o)
        have e2 := congrArg WL.log (wl_ostep o')
        simp only [wl] at e1 e2
        have h' : (⟨o.w, o.log⟩ : WL) = ⟨o'.w, o'.log⟩ := h
        rw [e1, e2, h']

theorem runO_wl (l : List UInt8) (o o' : Obs) (h : wl o = wl o') : wl (runO l o) = wl (runO l o') := by
  induction l generalizing o o' with
  | nil => exact h
  | cons b l ih =>
    show wl (runO l (frameO b o)) = wl (runO l (frameO b o'))
    refine ih _ _ (goO_wl _ _ _ ?_)
    have hw : o.w = o'.w := congrArg WL.w h
    have hl : o.log = o'.log := congrArg WL.log h
    simp only [wl, startO, hw, hl]

/-! ## Reachable states and the no-overflow assumption along the way -/

theorem reach_go (k : Nat) (s : NES) (hr : Reach s) (hu : (NES.frame.go k s).unmodelled = false) :
    Reach (NES.frame.go k s) := by
  induction k generalizing s with
  | zero => simp [NES.frame.go] at hu
  | succ k ih =>
    simp only [NES.frame.go] at hu ⊢
    split
    · exact hr
    · rename_i hd
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
      exact ih _ (Reach.step _ hr (by simpa using hd)) hu

theorem reach_runFrames (l : List UInt8) (s : NES) (hr : Reach s) (hu : (NES.runFrames l s).unmodelled = false) :
    Reach (NES.runFrames l s) := by
  induction l generalizing s with
  | nil => exact hr
  | cons b l ih =>
    show Reach (NES.runFrames l (NES.frame b 0 s))
    have hu1 : (NES.frame b 0 s).unmodelled = false := by
      cases e : (NES.frame b 0 s).unmodelled
      · rfl
      · have := Boot.WatchSim.runFrames_mono l _ e
        rw [show NES.runFrames (b :: l) s = NES.runFrames l (NES.frame b 0 s) from rfl] at hu
        rw [hu] at this; cases this
    refine ih _ ?_ (by exact hu)
    exact reach_go _ (startFrame b s) (Reach.start _ _ hr) hu1

theorem reach_stepN (n : Nat) (s : NES) (hr : Reach s) (h : ∀ j, j < n → (Boot.stepN j s).frameDone = false) :
    Reach (Boot.stepN n s) := by
  induction n generalizing s with
  | zero => exact hr
  | succ n ih =>
    exact ih _ (Reach.step _ hr (h 0 (by omega))) (fun j hj => h (j + 1) (by omega))

theorem runClean_append {S : Spec} (l₁ l₂ : List UInt8) (s : NES) (h : S.runClean (l₁ ++ l₂) s = true) :
    S.runClean l₂ (NES.runFrames l₁ s) = true := by
  induction l₁ generalizing s with
  | nil => exact h
  | cons b l ih =>
    simp only [List.cons_append, Spec.runClean, Bool.and_eq_true] at h
    exact ih _ h.2

theorem goClean_stepN {S : Spec} (n k : Nat) (x : NES) (h : ∀ j, j < n → (Boot.stepN j x).frameDone = false)
    (hg : S.goClean (k + n) x = true) (hc : S.okN x = true) :
    S.goClean k (Boot.stepN n x) = true ∧ S.okN (Boot.stepN n x) = true ∧
      NES.frame.go (k + n) x = NES.frame.go k (Boot.stepN n x) := by
  induction n generalizing x with
  | zero => exact ⟨hg, hc, rfl⟩
  | succ n ih =>
    have h0 : x.frameDone = false := h 0 (by omega)
    have hg' : S.goClean (k + n + 1) x = true := hg
    simp only [Spec.goClean, h0, Bool.false_or, Bool.and_eq_true] at hg'
    obtain ⟨a, b, c⟩ := ih (CPU.step.run x).2 (fun j hj => h (j + 1) (by omega)) hg'.2 hg'.1
    refine ⟨a, b, ?_⟩
    show NES.frame.go (k + n + 1) x = _
    simp only [NES.frame.go, h0, Bool.false_eq_true, ↓reduceIte]
    exact c

/-! ## The first entry of frame 32 -/

/-- `Boot.WatchSim.runFrames` for a state given by a variable (a closed `initial` makes the
elaborator unfold it). -/
theorem wrf (l : List UInt8) (s : NES) : (Watch.runFrames l ⟨s, false⟩).nes = NES.runFrames l s :=
  (Boot.WatchSim.runFrames l ⟨s, false⟩).1

def o0 : Obs := ⟨⟨initial, false⟩, [], false, 0⟩

theorem start_inv {S : Spec} {G : Nat → Plan.Core → Prop} {inputs : List UInt8} (H : Hyps) (hb : Boot.BootSpec)
    (h1 : ∀ c, Boot.Start c → G 0 c) (C : Ctx S G inputs.length) (hc : S.Assumes inputs) (hlen : 33 ≤ inputs.length) :
    ∃ fuel o, Inv S G inputs (runO inputs o0).log (runO inputs o0).w 32 fuel o := by
  let pre := inputs.take 32
  let b := inputs[32]'(by omega)
  let rest := inputs.drop 33
  have hsplit : inputs = pre ++ b :: rest := by
    simp only [pre, b, rest]
    rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hpre : pre.length = 32 := by simp [pre]; omega
  let o32 := runO pre o0
  have hw32 : o32.w = Watch.runFrames pre ⟨initial, false⟩ := runO_w pre o0
  have hn32 : o32.w.nes = NES.runFrames pre initial := by rw [hw32]; exact wrf pre initial
  obtain ⟨hl32, hu32, hf32⟩ := hb.1 pre (Nat.le_of_eq hpre)
  obtain ⟨n, hn40, hE⟩ := hb.2 pre hpre b
  let s := startFrame b (NES.runFrames pre initial)
  obtain ⟨hpro, hsize⟩ : ProOk 0 (Boot.stepN n s) ∧ (Boot.stepN n s).ram.size = 0x800 := H.boot pre hpre b n hE
  have hs : (startO b o32).w.nes = s := by show startFrame b o32.w.nes = s; rw [hn32]
  have hnd : ∀ j, j < n → (Boot.stepN j (startO b o32).w.nes).frameDone = false := fun j hj => by
    rw [hs]; exact ((hE.1 j (by omega)).1)
  let oN := ostepN n (startO b o32)
  have hsN : oN.w.nes = Boot.stepN n s := by rw [ostepN_nes, hs]
  let o : Obs := { oN with hij := false }
  have hFF : NES.frameFuel = 100000 := rfl
  -- the rest of the run
  have hrun : runO inputs o0 = runO rest (frameO b o32) := by
    rw [hsplit]; show List.foldl _ _ (pre ++ b :: rest) = _; rw [List.foldl_append]; rfl
  have hgo : goO NES.frameFuel (startO b o32) = goO (NES.frameFuel - n) oN := by
    rw [← goO_split _ n _ hnd, show NES.frameFuel - n + n = NES.frameFuel by omega]
  have hfin : wl (finO inputs 32 (NES.frameFuel - n) o) = ⟨(runO inputs o0).w, (runO inputs o0).log⟩ := by
    show wl (runO rest (goO (NES.frameFuel - n) o)) = _
    rw [hrun]
    show _ = wl (runO rest (goO NES.frameFuel (startO b o32)))
    rw [hgo]
    exact runO_wl _ _ _ (goO_wl _ _ _ rfl)
  -- no overflow from here
  have hcl := runClean_append pre (b :: rest) initial (by rw [← hsplit]; exact hc)
  simp only [Spec.runClean, Bool.and_eq_true] at hcl
  obtain ⟨⟨hc32, hgo32⟩, hrest⟩ := hcl
  obtain ⟨hgN, hcN, hgoN⟩ := goClean_stepN n (NES.frameFuel - n) s (fun j hj => (hE.1 j (by omega)).1)
    (by rw [show NES.frameFuel - n + n = NES.frameFuel by omega]; exact hgo32) hc32
  rw [show NES.frameFuel - n + n = NES.frameFuel by omega] at hgoN
  have hreach : Reach oN.w.nes := by
    rw [hsN]
    refine reach_stepN n s ?_ (fun j hj => (hE.1 j (by omega)).1)
    exact Reach.start _ _ (reach_runFrames pre initial Reach.init hu32)
  -- the first run
  have hfault : oN.w.fault = false := by
    cases e : oN.w.fault
    · rfl
    · rw [show oN.w = _ from ostepN_w n _] at e
      rcases (Boot.WatchSim.stepN n _).2 e with h | h
      · have : (startO b o32).w.fault = o32.w.fault := rfl
        rw [this, hw32] at h
        unfold cpuFault at hf32
        rw [hf32] at h; cases h
      · rw [hs, (hE.1 n (Nat.le_refl _)).2.1] at h; cases h
  rw [hsN] at hreach
  let Λ := (runO inputs o0).log
  let t0 : Mach Tape := (Replay.coreOf (Boot.stepN n s)).on ⟨Λ.drop o.log.length⟩
  have hrel : TRel o t0 :=
    { regs := by rw [show o.w.nes = Boot.stepN n s from hsN]; rfl
      ram := fun i => by rw [show o.w.nes = Boot.stepN n s from hsN]; rfl
      size := by rw [show o.w.nes = Boot.stepN n s from hsN]; exact hsize
      prg := fun a => by rw [show o.w.nes = Boot.stepN n s from hsN]; rfl
      ctrl := by rw [show o.w.nes = Boot.stepN n s from hsN]; rfl
      dead := by rw [show o.w.nes = Boot.stepN n s from hsN]; exact hpro.2.2.2.2.2.2.2.2.2.1
      fault := fun h => by rw [show o.w.fault = oN.w.fault from rfl, hfault] at h; cases h
      dma := fun h => by
        rw [show o.w.nes = Boot.stepN n s from hsN, hpro.2.2.2.2.2.2.2.2.1] at h; cases h }
  have hcl0 : S.Clean t0 0 := fun i hi => by
    have : i = 0 := by omega
    subst this
    show S.ok t0.p.ram = true
    rw [← okN_eq S hrel, show o.w.nes = Boot.stepN n s from hsN]; exact hcN
  have hstart : Boot.Start t0.core := hE.2.2.2
  refine ⟨NES.frameFuel - n, o, ⟨hfin, by decide, by omega, ?_, by omega, fun _ => ?_, ?_, ?_, ?_⟩,
    0, t0, 32, h1 _ hstart, Nat.le_refl _, Nat.le_refl _, ?_⟩
  · rw [show o.w.nes = Boot.stepN n s from hsN]; exact hreach
  · have := hpro.2.2.2.2.2.2.1; rw [show o.w.nes = Boot.stepN n s from hsN, hFF]
    unfold fp at this ⊢; omega
  · rw [show o.w.nes = Boot.stepN n s from hsN]; exact hcN
  · rw [show o.w.nes = Boot.stepN n s from hsN]; exact hgN
  · rw [show o.w.nes = Boot.stepN n s from hsN, ← hgoN]
    exact hrest
  · have hpro' : ProOk 0 o.w.nes := by rw [show o.w.nes = Boot.stepN n s from hsN]; exact hpro
    refine Phase.pro 0 (fp o.w.nes) 0 0 0 (by decide) hpro' ⟨⟨hrel, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _),
      hcl0, rfl, rfl⟩ ⟨hpro'.2.2.2.2.2.2.1, by simp, by simp, ?_⟩
      (fun i i' h1 h2 => by
        have : i' = 0 := by omega
        subst this; have : i = 0 := by omega
        subst this; rw [cycles_self]; exact Nat.le_refl _)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    show meff 32 o.w.nes = 32 + 0
    rw [meff_nd 32 hpro'.2.2.2.2.2.2.2.2.2.2.2.1]

/-! ## The theorem -/

/-- **The NES side for any goal, with a clock.** Let `G q c` be an invariant of handler entry states
`c` with `q` frames charged since frame 32. It holds at the first entry with nothing charged; a
handler run from such a state, on any clean prefix, is fault-free and regular and does not show
the event; and it holds at the next entry, with at most one more frame charged, or two if the run
did the area clear. All of this is needed only while `q < T`. Then nothing shorter than
`32 + T + 1` frames shows the event or trips a CPU-side guard. -/
theorem timed_of (H : Hyps) (hb : Boot.BootSpec) (S : Spec) (G : Nat → Plan.Core → Prop) (T : Nat)
    (h1 : ∀ c, Boot.Start c → G 0 c)
    (h2 : ∀ q (t : Mach Tape), q < T → G q t.core → ∀ k, t.Inside k → S.Clean t k →
      (Mach.run k t).p.bad = false ∧ RegPc Tape t k ∧ S.out (Mach.run k t).p.ram = false)
    (h3 : ∀ q (t : Mach Tape), q < T → G q t.core → ∀ k, t.Done k → S.Clean t k →
      ∃ q', (q' ≤ q + 1 ∨ (q' ≤ q + 2 ∧ t.Clears k)) ∧ G q' (enterCore (Mach.run k t).core)) :
    S.Bound (32 + T + 1) := by
  intro inputs hT hc
  by_cases hlen : inputs.length ≤ 32
  · obtain ⟨_, _, c⟩ := hb.1 inputs hlen
    exact ⟨S.out_mode _ (Boot.Taint.startup32 inputs hlen).2.1, c⟩
  have C : Ctx S G inputs.length :=
    ⟨H, fun q t hq hG k hi hcl => h2 q t (by omega) hG k hi hcl,
      fun q t hq hG k hd hcl => h3 q t (by omega) hG k hd hcl⟩
  obtain ⟨fuel, o, hI⟩ := start_inv H hb h1 C hc (by omega)
  have hfin := loop C _ 32 fuel o (Nat.le_refl _) hI
  have hw : (runO inputs o0).w = Watch.runFrames inputs ⟨initial, false⟩ := runO_w inputs o0
  have e2 : (Watch.runFrames inputs ⟨initial, false⟩).nes = NES.runFrames inputs initial :=
    wrf inputs initial
  refine ⟨?_, ?_⟩
  · rw [← e2, ← hw]; exact hfin.1
  · unfold cpuFault; rw [← hw]; exact hfin.2

/-! ## The untimed statement of `Plan.Interface` -/

/-- The chain of completed runs that `Leaving` asks for, up to the entry state `c` with `q` frames
charged. -/
inductive Chain (Start : Plan.Core → Prop) : Nat → Plan.Core → Prop
  | start (t : Mach Tape) : Start t.core → Chain Start 0 t.core
  | link {q q' k : Nat} (t : Mach Tape) (c : Plan.Core) : Chain Start q t.core → t.Done k → t.Clean k →
      t.NotLeft k → c = enterCore (Mach.run k t).core → q + 1 ≤ q' → (t.Clears k → q + 2 ≤ q') →
      Chain Start q' c

/-- A chain as `Leaving` indexes it, with the last entry state on a machine of the caller's choice. -/
theorem Chain.index {Start : Plan.Core → Prop} {q : Nat} {c : Plan.Core} (h : Chain Start q c) :
    ∀ u : Mach Tape, u.core = c → ∃ N, ∃ (t : Nat → Mach Tape) (f k : Nat → Nat),
      Start (t 0).core ∧ 32 ≤ f 0 ∧
      (∀ i, i < N → (t i).Done (k i) ∧ (t i).Clean (k i) ∧ (t i).NotLeft (k i) ∧
        (t (i + 1)).core = enterCore (Mach.run (k i) (t i)).core ∧
        f i + 1 ≤ f (i + 1) ∧ ((t i).Clears (k i) → f i + 2 ≤ f (i + 1))) ∧
      t N = u ∧ f N = 32 + q := by
  induction h with
  | start t h => exact fun u hu => ⟨0, fun _ => u, fun _ => 32, fun _ => 0, by rw [hu]; exact h,
      Nat.le_refl _, fun i h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩
  | @link q q' k' s c _ hd hcl hnl hc h1 h2 ih =>
    intro u hu
    obtain ⟨N, t, f, kk, hst, hb, hlink, htN, hfN⟩ := ih s rfl
    refine ⟨N + 1, fun i => if i = N + 1 then u else t i, fun i => if i = N + 1 then 32 + q' else f i,
      fun i => if i = N then k' else kk i, ?_, ?_, fun i hi => ?_, by simp, by simp⟩
    · simpa using hst
    · simpa using hb
    · by_cases hiN : i = N
      · subst hiN
        have e : i ≠ i + 1 := by omega
        simp only [e, ↓reduceIte]
        rw [htN, hfN]
        exact ⟨hd, hcl, hnl, hu.trans hc, by omega, fun h => by have := h2 h; omega⟩
      · have e1 : i ≠ N + 1 := by omega
        have e2 : i + 1 ≠ N + 1 := by omega
        simp only [e1, e2, hiN, ↓reduceIte]
        exact hlink i (by omega)

theorem Chain.leaving {Start : Plan.Core → Prop} {q frames k : Nat} {u : Mach Tape}
    (h : Chain Start q u.core) (hin : u.Inside k) (hcl : u.Clean k)
    (hl : leftRam (Mach.run k u).p.ram = true) (hs : 32 + q + 1 ≤ frames) :
    Nonempty (Leaving Start frames) := by
  obtain ⟨N, t, f, kk, hst, hb, hlink, htN, hfN⟩ := h.index u rfl
  refine ⟨@Leaving.mk Start frames Tape _ N t f (fun i => if i = N then k else kk i) hst hb
    (fun i hi => ?_) ?_ ?_⟩
  · simp only [show i ≠ N by omega, ↓reduceIte]; exact hlink i hi
  · simp only [↓reduceIte]; rw [htN]; exact ⟨hin, hcl, hl⟩
  · rw [hfN]; exact hs

/-- **`Hardware Boot.Start RegPc`**, from the NES hypotheses and the boot theorem: the timed
theorem at the invariant "reached by a chain of runs that never showed the level as left". -/
theorem hardware_of (H : Hyps) (hb : Boot.BootSpec) : Plan.Hardware Boot.Start RegPc := by
  intro G h1 h2 h3 inputs hc
  by_cases hF : Nonempty (Leaving Boot.Start inputs.length)
  · exact Or.inr hF
  refine Or.inl ?_
  have nl : ∀ q (t : Mach Tape), q < inputs.length - 32 → Chain Boot.Start q t.core →
      ∀ k, t.Inside k → t.Clean k → leftRam (Mach.run k t).p.ram = false := fun q t hq h k hi hcl => by
    cases e : leftRam (Mach.run k t).p.ram
    · rfl
    · exact absurd (h.leaving hi hcl e (by omega)) hF
  have key := timed_of H hb oneOne (fun q c => G c ∧ Chain Boot.Start q c) (inputs.length - 32)
    (fun c hs => ⟨h1 c hs, by
      have := Chain.start (Start := Boot.Start) (⟨c.p, c.ctrl, ⟨[]⟩⟩ : Mach Tape) hs; exact this⟩)
    (fun q t hq hG k hi hcl =>
      ⟨(h2 Tape t hG.1 k hi hcl).1, (h2 Tape t hG.1 k hi hcl).2, nl q t hq hG.2 k hi hcl⟩)
    (fun q t hq hG k hd hcl => by
      have hn : t.NotLeft k := fun j hj => nl q t hq hG.2 j (fun i hi => hd.1 i (by omega))
        (fun i hi => hcl i (by omega))
      classical
      refine ⟨if t.Clears k then q + 2 else q + 1, ?_, h3 Tape t hG.1 k hd hcl hn, ?_⟩
      · split
        · exact Or.inr ⟨Nat.le_refl _, by assumption⟩
        · exact Or.inl (Nat.le_refl _)
      · refine Chain.link t _ hG.2 hd hcl hn rfl ?_ (fun h => ?_)
        · split <;> omega
        · rw [if_pos h]; exact Nat.le_refl _)
  exact key inputs (by omega) (by unfold Spec.Assumes; rw [runClean_oneOne]; exact hc)

/-- **`Hardware Boot.Start RegPc`**, from the NES hypotheses. -/
theorem hardware (H : Hyps) : Plan.Hardware Boot.Start RegPc := hardware_of H Boot.boot

end Smb.Hardware.Main

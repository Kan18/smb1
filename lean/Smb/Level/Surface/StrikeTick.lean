import Smb.Level.Surface.StrikeRun
import Smb.Level.Surface.StrikeFar
import Smb.Level.Surface.StrikeSoonPlay
import Smb.Level.Surface.StrikeSoonMove
import Smb.Level.Surface.StrikeSoonSize
import Smb.Level.Surface.StrikeSoonLie
import Smb.Level.Surface.StrikeFarPlay
import Smb.Level.Surface.StrikeFarMove
import Smb.Level.Surface.StrikeFarSize
import Smb.Level.Surface.StrikeFarLie
import Smb.Level.Surface.StrikeLastPlay
import Smb.Level.Surface.StrikeLastMove
import Smb.Level.Surface.StrikeLastSize
import Smb.Level.Surface.StrikeLastLie
import Smb.Level.Surface.StrikeSoonHit
import Smb.Level.Surface.StrikeFarHit
import Smb.Level.Surface.StrikeLastHit
import Smb.Level.Surface.VoidSet
import Smb.Level.Surface.BlocksRest
import Smb.Level.Surface.CommonBase

/-!
# What a tick does to the struck blocks, behind the exit pipe

`Busied.went`: a tick from the common class, in normal control or hurt, for a Mario of any size, anywhere on the screen. It is paused, or it does a `Turn`, or he has struck a block: then he was left of pixel
2751 (`Near`), and both slots have `Life` behind it (`Went`). `went` is the same from `Path` or `Leapt`. `kept_life`: so `Life` is carried, beside `Voided`. A hurt Mario can strike too: from `$747` = `$F0`
down to `$CA` his own routine runs, and he may be on the way up.
-/
namespace Smb.Level.Surface.Strike
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Bed Stride
open Bounce (Life maxRuns Struck quietC)

variable {A : Area} {K : Kit A} {S : Prop} {r s x y : Ram} {c c' : Plan.Core}

/-! ## What the stations need -/

theorem less {m : Follow} (h : (more m).Still x y) : m.Still x y := ⟨fun a ha => h.1 a (List.mem_append_left _ ha), h.2⟩

theorem count_same (h : Counted x y) : ∀ i ∈ moreL ++ bufL, y i = x i := fun i hi => h.2 i (more_low i hi).2.2.1
theorem tick_same (h : Tocked x y) : ∀ i ∈ moreL ++ bufL, y i = x i := fun i hi => h.2.2.2 i (more_low i hi).2.2.2 (more_low i hi).2.2.1
theorem step_same (h : Play.Stepped x y) : ∀ i ∈ moreL ++ bufL, y i = x i := fun i hi => h.same i (more_low i hi).1 (more_low i hi).2.1
theorem size_same (h : Sizing x y) : ∀ i ∈ moreL ++ bufL, y i = x i := fun i hi => h.same i (more_low i hi).1 (more_low i hi).2.1

/-- No points are waiting. -/
def Calm (r : Ram) : Prop := ∀ d ∈ quietC, d.2.mem (r d.1) = true
theorem Calm.same (h : Calm x) (e : ∀ i ∈ moreL ++ bufL, y i = x i) : Calm y := fun d hd => by rw [e _ (List.mem_append_left _ (clear_more hd))]; exact h d hd
theorem Calm.still {m : Follow} (h : Calm x) (e : (more m).Still x y) : Calm y := h.same fun i hi => e.1 i (more_held hi)

theorem list_need : ∀ {l : List (Joint A)}, (∀ j ∈ l, (∀ r : Ram, Calm r → j.need r) ∧ ∀ x y, j.eff x y → Struck x y) → ∀ {m : Follow}, (∀ d ∈ quietC, d.1 ∈ m.held) → ∀ {r : Ram}, Calm r →
    Needs2 m (l.map fun j => (Play.Kind.opt, j, hitM)) r
  | [], _, _, _, _, _ => trivial
  | j :: l, hl, m, hm, r, q => by
    have hl' := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    refine ⟨fun _ => list_need hl' hm q, fun a st => ⟨(hl j List.mem_cons_self).1 a fun d hd => by rw [st.1 _ (hm d hd)]; exact q d hd, fun b ef => ?_⟩⟩
    exact list_need hl' (fun d hd => clear_more hd) ((hl j List.mem_cons_self).2 a b ef).quiet
theorem strikes_need (K : Kit A) {m : Follow} {r : Ram} (q : Calm r) : Needs2 (more m) K.strikes r := list_need K.blows (fun _ hd => more_held (List.mem_append_left _ (clear_more hd))) q

theorem with_mem {ups : List Cells} (u : ∃ l ∈ ups, ∀ d ∈ l, d.2.mem (y d.1) = true) (b : ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) : ∃ l ∈ K.with_ ups, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨l, hl, kl⟩ := u
  obtain ⟨v, hv, kv⟩ := b
  exact ⟨l ++ v, List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨l, hl, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (kl z) (kv z)⟩

theorem first_poised (e : ∀ i ∈ cells, s i = r i) : ∀ i ∈ poised.held, s i = r i := fun i hi => e i (List.mem_append_left _ ((by decide : ∀ i ∈ poised.held, i ∈ Void.firsts) i hi))

theorem first_calm (h : Calm r) (e : ∀ i ∈ cells, s i = r i) : Calm s := fun d hd => by rw [e _ (List.mem_append_right _ (clear_more hd))]; exact h d hd

theorem plays_needs (calm : Calm r) (up : Promised Bed.heights r) (at_ : Promised K.bands r) (e : ∀ i ∈ cells, s i = r i) : Needs2 (more poised) K.plays s := by
  refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
  have h2 : b = a := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨trivial, fun y _ h6 => ?_⟩, fun b h6 => strikes_need K ?_⟩
  rotate_left
  · exact ((((first_calm calm e).still h1).still h3).same (count_same h4)).still h5 |>.same (step_same h6)
  have dl : Delayed r x := fun i hi n => (delayed ((less h1).trans (less h3)) h4 (less h5) i hi n).trans (first_poised e i hi)
  exact with_mem (up x y dl h6) (at_ x y dl h6)

theorem hurt_needs {j : Joint A} {ups : List Cells} (calm : Calm r) (hs : ∀ x y, j.eff x y → ∀ i ∈ moreL ++ bufL, y i = x i) (hj : ∀ x, j.need x) (up : Awaits j.eff ups r)
    (at_ : ∀ x y, Play.Ready r x → j.eff x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) (e : ∀ i ∈ cells, s i = r i) :
    Needs2 (more poised) ((.must, pauseJoint A K.lim, more poised) :: (.gate, tickJoint A K.lim K.tock, more poised) :: (.each, altJoint j (K.with_ ups), more Void.way) :: K.strikes) s := by
  refine Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => ?_⟩
  have h2 : b = a := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
  have h4 : Tocked a' b' := h4
  refine Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨hj x, fun y _ h6 => ?_⟩, fun b h6 => strikes_need K ?_⟩
  rotate_left
  · exact ((((first_calm calm e).still h1).still h3).same (tick_same h4)).still h5 |>.same (hs _ _ h6)
  have k1 := (less h1).trans (less h3)
  have rs : poised.Still r s := .of_same fun i hi => first_poised e i ((by decide : ∀ i ∈ poised.cells, i ∈ poised.held) i hi)
  exact with_mem (up x y (fun i hi n n' => (delayed2 k1 h4 (less h5) i hi n n').trans (first_poised e i hi)) h6)
    (at_ x y (ready_tick (still_poised (rs.trans k1)) h4 (still_poised (less h5))).1 h6)

theorem lies_needs (s : Ram) : Needs2 (more waiting) K.lies s :=
  Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩

theorem hits_needs (s : Ram) : Needs2 (more waiting) K.hits s :=
  Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => Needs2.cons (fun h => nomatch h) fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
/-- The frame behind the hit: at the enemies `$747` is `$FE`, and he lies. -/
theorem hits_sleep (F : Front r) (eA : r 0x0E = 0xA) (z : r 0x70B = 0 ∨ r 0x70B = 1) (e7 : r 0x747 = 0xFF) (e : ∀ i ∈ cells, s i = r i) (t : Trip false true (more waiting) (effs2 K.hits) s x) : Shrink.Sleeps x := by
  obtain ⟨a, b, k1, k2, t⟩ := t.must
  have k2 : b = a := k2
  subst k2
  obtain ⟨a', b', k3, k4, t⟩ := t.goes
  have k4 : Tocked a' b' := k4
  have old {i : UInt16} (hi : i ∈ (more waiting).held) (hc : i ∈ cells) : a' i = r i := (k3.1 i hi).trans ((k1.1 i hi).trans (e i hc))
  have on {i : UInt16} (hm : i ∈ (more asleep).held) (hi : i ∈ (more waiting).held) (hc : i ∈ cells) (n7 : i ≠ 0x747) (n9 : i ≠ 9) : x i = r i :=
    (t.2.1 i hm).trans ((k4.2.2.2 i n7 n9).trans (old hi hc))
  have seven : x 0x747 = 0xFE := by
    rw [show x 0x747 = b' 0x747 from t.2.1 _ (show (0x747 : UInt16) ∈ (more asleep).held by decide), k4.2.1, old (by decide) (by decide), e7]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [on (i := 0x0E) (by decide) (by decide) (by decide) (by decide) (by decide), eA]; decide
  · rw [on (i := 0x70B) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact z
  · rw [seven]; decide
  · rw [seven]; decide
  · rw [on (i := 0x746) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact F.task
  · rw [on (i := 0x7F8) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact F.hundred

/-! ## The checks -/

structure Kit.Checks (K : Kit A) : Prop where
  spec : A.spec = oneOne
  wide : ∀ {r}, A.Mem r → last.Mem r
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  gate : ∃ h, K.gate h = true
  plays : ∃ h, K.half h K.plays poised st8 = true
  moves : ∃ h, K.half h K.moves poised (stSmart 0) = true
  sizes : ∃ h, K.half h K.sizes poised (stSmart 1) = true
  lies : ∃ h, (Void.Ways.lain.all fun d => K.half h K.lies waiting (stLull d)) = true
  hits : ∃ h, K.half h K.hits waiting justHit = true

theorem soon_checks : soonK.Checks := ⟨Open.soon_spec, fun m => ((Bed.sheet_mem Open.sheet_soon).1 m).1, Bed.Loads.spec Open.soon_loads (by native_decide), ⟨_, soon_gate⟩, ⟨_, soon_plays⟩, ⟨_, soon_moves⟩, ⟨_, soon_sizes⟩, ⟨_, soon_lies⟩, ⟨_, soon_hits⟩⟩
theorem far_checks : farK.Checks := ⟨Unstruck.soon_spec, fun m => ((Bed.sheet_mem Unstruck.sheet_soon).1 m).1, Unstruck.soon_checks.ext, ⟨_, far_gate⟩, ⟨_, far_plays⟩, ⟨_, far_moves⟩, ⟨_, far_sizes⟩, ⟨_, far_lies⟩, ⟨_, far_hits⟩⟩
theorem last_checks : lastK.Checks := ⟨Unstruck.last_spec, fun m => ((Bed.sheet_mem Unstruck.sheet_last).1 m).1, Unstruck.last_checks.ext, ⟨_, last_gate⟩, ⟨_, last_plays⟩, ⟨_, last_moves⟩, ⟨_, last_sizes⟩, ⟨_, last_lies⟩, ⟨_, last_hits⟩⟩

theorem within (m : Follow) (st : Cells) (h : (m.cells ++ st.map (·.1)).all Void.firsts.contains = true) : ((more m).cells ++ st.map (·.1)).all (cells ++ bufL).contains = true := by
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h ⊢
  intro a ha
  have old {a : UInt16} (ha : a ∈ m.cells ++ st.map (·.1)) : a ∈ cells ++ bufL := List.mem_append_left _ (List.mem_append_left _ (h a ha))
  simp only [more, Follow.cells, List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact old (List.mem_append_left _ (List.mem_append_left _ ha))
  · rcases ha with ha | ha
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · exact List.mem_append_right _ ha
  · exact old (List.mem_append_left _ (List.mem_append_right _ ha))
  · exact old (List.mem_append_right _ ha)

theorem no_gate (K : Kit A) {j : Joint A} {m : Follow} : ∀ e ∈ effs2 ((.each, j, m) :: K.strikes), e.1 ≠ .gate := fun e h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact Play.Kind.noConfusion
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hj
  exact Play.Kind.noConfusion

/-! ## One frame in one area -/

theorem Kit.Checks.run (C : K.Checks) (hS : K.blow ≠ [] → S) (he : Entry last.Between c) (F : Front c.p.ram) (mm : A.Mem c.p.ram)
    (mode : (c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∧ Promised Bed.heights c.p.ram ∧ Promised K.bands c.p.ram) ∨ (Smb.Level.Surface.Void.Aching c.p.ram ∧
      (c.p.ram 0x70B = 0 → Awaits Play.Stepped Bed.heights c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Play.Stepped x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true) ∧
      (c.p.ram 0x70B = 1 → Awaits Sizing Rest.stands c.p.ram ∧ ∀ x y, Play.Ready c.p.ram x → Sizing x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true))) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Went S c.p.ram c'.p.ram := by
  have w := Void.within_poised
  simp only [Bool.and_eq_true] at w
  obtain ⟨⟨⟨w8, w0⟩, w1⟩, wl⟩ := w
  have en : Entry passing.Between c := Area.ending_entry last_fits he F.timed
  have fin {m : Follow} {js : List (Station A)} {st : Cells} (H : ∃ h, K.half h js m st = true) (wi : (m.cells ++ st.map (·.1)).all Void.firsts.contains = true)
      (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : ∀ s, (∀ i ∈ cells, s i = c.p.ram i) → Needs2 (more m) js s)
      (here : ∀ {s a}, (∀ k, Life k maxRuns s) → Trip false true (more m) (effs2 js) s a → Here S s a) (stop : ∀ {s a}, Trip true false (more m) (effs2 js) s a → (more m).Still s a) (rests : ∀ i ∈ restL, i ∈ m.held)
      (sl : c.p.ram 0x747 = 0xFF → ∀ {s a}, (∀ i ∈ cells, s i = c.p.ram i) → Trip false true (more m) (effs2 js) s a → Shrink.Sleeps a) :
      ∀ k c', Tick oneOne c k c' → k = 1 ∧ Went S c.p.ram c'.p.ram := by
    have inn : ∀ d ∈ st, d.1 ∈ cells := fun d hd => by
      have := List.all_eq_true.1 wi d.1 (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))
      exact List.mem_append_left _ (by simpa using this)
    have x := (Shrink.passing_tick (R := Went S) en fun d a hf er => by
      rw [← er] at F mm hst n sl
      exact body (m := m) (js := js) (st := st) ⟨K.lim, C.gate, H, within m st wi, C.ext⟩ K.start C.spec C.wide a hf (by rw [er]; exact en.ram.two) mm F (fun d hd => ⟨inn d hd, hst d hd⟩) n here stop rests sl).2
    exact fun k c' t => ⟨(x k c' t).1, (x k c' t).2.ram.2⟩
  rcases mode with ⟨e8, z7, z, up, at_⟩ | ⟨a, m0, m1⟩
  · refine fin C.plays w8 (fun d hd => ?_) (fun _ e => plays_needs (clear_of F.timed) up at_ e) (fun l t => three_here (K := K) hS (fun _ _ => count_same) (fun _ _ => step_same) l t) (fun t => halted t (no_gate K)) (by decide) fun e => by rw [z7] at e; cases e
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · have seven := (c.p.ram 0x747).toNat_lt
    have lying (d) (hd : d ∈ Void.Ways.lain) (e : d.1 = 0xA) (h : Play.within d.2.1 d.2.2 (c.p.ram 0x747) = true) (n7 : c.p.ram 0x747 ≠ 0xFF) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Went S c.p.ram c'.p.ram := by
      obtain ⟨g, hg⟩ := C.lies
      refine fin ⟨g, List.all_eq_true.1 hg d hd⟩ (List.all_eq_true.1 wl d hd) (fun x hx => ?_) (fun s _ => lies_needs s) (fun _ t => lies_here t) lies_stop (by decide) fun e => absurd e n7
      simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, a.task, e]
      · exact mem_bytes.2 h
    by_cases ff : c.p.ram 0x747 = 0xFF
    · refine fin C.hits (by decide) (fun x hx => ?_) (fun s _ => hits_needs s) (fun _ t => hits_here t) hits_stop (by decide) fun _ _ _ e t => hits_sleep F a.task a.size ff e t
      simp only [justHit, stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, a.task]
      · exact mem_bytes.2 (by rw [ff]; decide)
    by_cases top : 0xF1 ≤ (c.p.ram 0x747).toNat
    · exact lying (0xA, 0xF1, 0xFF) (by decide) rfl (within_iff.2 ⟨top, by show _ ≤ 255; omega⟩) ff
    by_cases low : (c.p.ram 0x747).toNat = 0xC9
    · exact lying (0xA, 0xC9, 0xC9) (by decide) rfl (within_iff.2 ⟨by show 201 ≤ _; omega, by show _ ≤ 201; omega⟩) ff
    have rng : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 ⟨by have := a.count; show 202 ≤ _; omega, by show _ ≤ 240; omega⟩
    have st (z : UInt8) (e : c.p.ram 0x70B = z) : ∀ d ∈ stSmart z, d.2.mem (c.p.ram d.1) = true := fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, a.task]
      · exact mem_bytes.2 rng
      · simp [VS.mem, e]
    rcases a.size with z | z
    · exact fin C.moves w0 (st 0 z) (fun _ e => hurt_needs (clear_of F.timed) (fun _ _ => step_same) (fun _ => trivial) (m0 z).1 (m0 z).2 e) (fun l t => three_here (K := K) hS (fun _ _ => tick_same) (fun _ _ => step_same) l t) (fun t => halted t (no_gate K)) (by decide) fun e => absurd e ff
    · exact fin C.sizes w1 (st 1 z) (fun _ e => hurt_needs (clear_of F.timed) (fun _ _ => size_same) (fun _ => trivial) (m1 z).1 (m1 z).2 e) (fun l t => three_here (K := K) hS (fun _ _ => tick_same) (fun _ _ => size_same) l t) (fun t => halted t (no_gate K)) (by decide) fun e => absurd e ff
where
  lies_stop {s a : Ram} (t : Trip true false (more waiting) (effs2 K.lies) s a) : (more waiting).Still s a := by
    obtain ⟨a0, a1, h1, h2, t⟩ := Trip.must t
    have h2 : a1 = a0 := h2
    subst h2
    rcases t.gate with t | ⟨_, _, _, _, t⟩
    · exact h1.trans t
    · cases t.1

  hits_stop {s a : Ram} (t : Trip true false (more waiting) (effs2 K.hits) s a) : (more waiting).Still s a := by
    obtain ⟨a0, a1, h1, h2, t⟩ := Trip.must t
    have h2 : a1 = a0 := h2
    subst h2
    rcases t.gate with t | ⟨_, _, _, _, t⟩
    · exact h1.trans t
    · cases t.1
  hits_here {s y : Ram} (t : Trip false true (more waiting) (effs2 K.hits) s y) : Here S s y := by
    obtain ⟨a, b, k1, k2, t⟩ := t.must
    have k2 : b = a := k2
    subst k2
    obtain ⟨a', b', k3, k4, t⟩ := t.goes
    have k4 : Tocked a' b' := k4
    exact .quiet fun i hi => (t.2.1 i (more_held hi)).trans ((k4.2.2.2 i (more_low i hi).2.2.2 (more_low i hi).2.2.1).trans ((k3.1 i (more_held hi)).trans (k1.1 i (more_held hi))))

/-! ## The tick -/

/-- What is known where he strikes a block: he is left of pixel 2751. -/
def Near (r : Ram) : Prop := pace r < Unstruck.from_

theorem gone_empty (V : Void.Voided r) : ∀ a ∈ Unstruck.gone, r a.toUInt16 = 0 := fun a ha => V.emptied a ((by decide : ∀ a ∈ Unstruck.gone, a ∈ Void.emptied) a ha)

/-- **What a tick does to the blocks.** -/
theorem _root_.Smb.Level.Surface.Laid.went (L : Laid c) (V : Void.Voided c.p.ram) (F : Front c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Smb.Level.Surface.Void.Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Went (Near c.p.ram) c.p.ram c'.p.ram := by
  have he : Entry last.Between c := L.ride.near.1.widen near_last_area
  have g := L.timely.keel
  have gap := g.gap
  have scr := L.screen
  have fin := L.opened.fin
  have hale := L.hale
  have none {A : Area} {K : Kit A} (e : K.blow = []) : K.blow ≠ [] → Near c.p.ram := fun n => absurd e n
  rcases L.opened.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · by_cases lo : Unstruck.from_ ≤ pace c.p.ram
    · have near := Unstruck.screen_near hale lo
      refine far_checks.run (none rfl) he F ((Bed.sheet_mem Unstruck.sheet_soon).2 ⟨he.ram.mem, Unstruck.without_holds s (gone_empty V)⟩) ?_
      rcases mode with ⟨e8, z7, z⟩ | a
      · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), Unstruck.way_on hale z (by rw [e8]; decide) lo near (by omega)⟩
      · exact .inr ⟨a, fun z => ⟨u.1 z, Unstruck.far_step hale z (by rw [a.task]; decide) lo near (by omega)⟩, fun z => ⟨u.2 z, Unstruck.far_stay hale lo near (by omega)⟩⟩
    refine soon_checks.run (fun _ => Nat.lt_of_not_le lo) he F ((Bed.sheet_mem Open.sheet_soon).2 ⟨he.ram.mem, s⟩) ?_
    have any (y : Ram) : ∃ l ∈ soonK.bands, ∀ d ∈ l, d.2.mem (y d.1) = true := ⟨[], List.mem_singleton.2 rfl, fun _ h => nomatch h⟩
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), fun _ y _ _ => any y⟩
    · exact .inr ⟨a, fun z => ⟨u.1 z, fun _ y _ _ => any y⟩, fun z => ⟨u.2 z, fun _ y _ _ => any y⟩⟩
  · refine last_checks.run (none rfl) he F ((Bed.sheet_mem Unstruck.sheet_last).2 ⟨he.ram.mem, Unstruck.without_holds s (gone_empty V)⟩) ?_
    rcases mode with ⟨e8, z7, z⟩ | a
    · exact .inl ⟨e8, z7, z, awaits_promised (u.1 z), Open.places_on hale z (by rw [e8]; decide) (by omega) hi⟩
    · have Tr : Truck Rest.lastKit.watch Rest.lullLast.listEnd 3539 2880 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by omega⟩, fun _ => Nat.le_of_eq gap, by omega, scr⟩
      exact .inr ⟨a, fun z => ⟨u.1 z, Void.last_bands (fine_step hale z (by rw [a.task]; decide) Tr g (by decide)) hi⟩,
        fun z => ⟨u.2 z, Void.last_bands (fine_stay hale Tr g (by decide)) hi⟩⟩

open Smb.Level.Surface.Common (Busied Path Leapt)
variable {n q : Nat}

theorem no_fire : (foeSlots.all fun k => !(gAt late.G k.kind).mem 0x16) = true := by native_decide

theorem _root_.Smb.Level.Surface.Common.Busied.went (B : Busied n q c) (V : Void.Voided c.p.ram) (hq : q < 1910) (life : ∀ k, Life k maxRuns c.p.ram) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Went (Near c.p.ram) c.p.ram c'.p.ram := by
  have p := B.placed.2
  have l := B.left
  have cool : ∀ k : Foe, c.p.ram k.kind ≠ 0x16 := fun k e => by
    have g := B.roamed.entry.ram.mem.glob k.kind
    have no := List.all_eq_true.1 no_fire k (mem_foeSlots k)
    rw [e] at g; rw [g] at no; cases no
  refine B.laid.went V ⟨B.untouched.timer.toTimed, B.untouched.task, cool, hundred B.untouched.timer.digits (B.hundred hq), life⟩ B.ready (by omega) ?_
  rcases B.mode with ⟨e, k⟩ | ⟨e, k⟩
  · exact .inl ⟨e, k.freeze, k.size⟩
  · exact .inr ⟨e, k.1, k.2.imp id (·.1)⟩

/-- From normal control: `Path` or `Leapt`. -/
theorem went (h : Path n q c ∨ Leapt n q c) (b : Common.Base q c) (hq : q < 1910) (life : ∀ k, Life k maxRuns c.p.ram) (t : Tick oneOne c 1 c') : Went (Near c.p.ram) c.p.ram c'.p.ram :=
  ((h.elim Path.busied Leapt.busied).went b.1 hq life 1 c' t).2

/-- Every case keeps `Life`. -/
theorem Went.life (w : Went S r s) (l : ∀ k, Life k maxRuns r) : ∀ k, Life k maxRuns s := by
  cases w with
  | paused same _ _ => exact fun k => (l k).congr fun i hi => same k i (by revert i; decide)
  | turn t _ => exact fun k => (t.life k _ (l k)).mono (Nat.sub_le _ _)
  | struck _ h => exact h

/-- **`Life` is carried** from the exit pipe on, beside `Voided`. -/
theorem kept_life : Common.Kept fun _ c => Void.Voided c.p.ram ∧ ∀ k, Life k maxRuns c.p.ram where
  start a d h := ⟨h.voided, let z := h.at_rest; Bounce.both (.inl z.1) (.inl z.2.1)⟩
  next hq l B t e := ⟨Void.kept_voided.next hq l.1 B t e, ((B.went l.1 (by omega) l.2) 1 _ t).2.life l.2⟩

#print axioms Laid.went
#print axioms Busied.went
#print axioms kept_life
end Smb.Level.Surface.Strike

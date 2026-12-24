import Smb.Level.Play.HurtLegs
import Smb.Level.Play.Body

/-!
# What an injury leaves of him, in any area

`Area.Hurts.injured`: from normal control at the enemies, any size, any contact: if `$0E` is `$A` at the end of the frame, all of `kept` is as it was at the enemies, and the cells of the injury have the
values of `Injured`. `$754` is among `kept`: his size changes 15 frames later. `$1D` = 1 even if he stood on the ground.
-/
namespace Smb.Level.Play.Hurt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The facts `l` hold. -/
def Says (l : Cells) (r : Ram) : Prop := ∀ d ∈ l, d.2.mem (r d.1) = true

/-- What an injury leaves alone: all of `Idle.standing` but `$1D`, `$756`, `$775` and `$79F`, and `$754`, `$70B` and `$09`. -/
def kept : List UInt16 := 9 :: left.filter fun a => ![0x1D, 0x775].contains a

/-- **An injury between `q` and `r'`.** -/
structure Injured (q r' : Ram) : Prop where
  task : r' 0x0E = 0xA
  count : r' 0x747 = 0xFF
  state : r' 0x1D = 1
  scroll : r' 0x775 = 0
  small : r' 0x756 = 0
  blink : r' 0x79E = 8
  same : ∀ a ∈ kept, r' a = q a
  /-- An enemy did it, and nobody was stomped in this frame or just before; in an odd frame it can only have been a hammer. -/
  calm : r' 0x791 = 0 ∨ r' 0x09 &&& 1 = 1

variable {A : Area} {k : Area.Hurts A} {r r' x y a b : Ram} {m : Follow}

private theorem below {t : UInt16} (ht : t ≤ 0x1F5) {i : UInt16} (h : inRanges (hurtW 0x1F5) i = false) : inRanges (hurtW t) i = false := by
  simp only [inRanges, hurtW, List.any_cons, List.any_nil] at *
  bv_decide
theorem injure_did {t : UInt16} {req : Cells} (ht : t ≤ 0x1F5) (d : Did (injureFam t req) a b) :
    (Says killNew b ∧ b 0x70B = a 0x70B) ∨ (Says req a ∧ Says hurtNew b ∧ ∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  simp only [injureFam, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    exact .inl ⟨post, same _ (by decide) (by decide)⟩
  · obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    exact .inr ⟨fun d hd => pre d (mem_hurtPre.2 (.inl hd)), post, fun i hi h => same i hi (below ht h)⟩
/-- What `InjurePlayer` does. -/
theorem injure_eff (d : k.injureJ.eff a b) :
    (Says killNew b ∧ b 0x70B = a 0x70B) ∨ ((Says byFoe a ∨ Says byElse a) ∧ Says hurtNew b ∧ ∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) := by
  have e (z : (gAt A.G 0x756).sub (.set [0, 1, 2]) = true) {s : UInt8} {t : UInt16} {req : Cells} (h : A.familiesOk cutHints .top 0xD92C 0xD955 s (injureFam t req) = true)
      (hf : familiesFit (injureFam t req) (allW t) injureNew = true) (hw : saved.all (fun a => !inRanges (allW t) a) = true) : (injureAt z h hf hw).eff = Did (injureFam t req) := by
    unfold injureAt stretchJoint; rfl
  unfold Area.Hurts.injureJ orJoint at d
  simp only [e] at d
  rcases d with d | d
  · exact (injure_did (by decide) d).imp id fun ⟨p, q⟩ => ⟨.inl p, q⟩
  · exact (injure_did (by decide) d).imp id fun ⟨p, q⟩ => ⟨.inr p, q⟩
theorem force_eff (d : k.forceJ.eff a b) : b 0x0E = 0xB := by
  have e {s : UInt8} (h : A.familiesOk cutHints .top 0xD931 0xD955 s forceFam = true) (d : (forceAt h).eff a b) : Did forceFam a b := by
    unfold forceAt stretchJoint at d; exact d
  unfold Area.Hurts.forceJ orJoint at d
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, _⟩ := d.elim (e _) (e _)
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  simpa [VS.mem] using post (0x0E, .set [0xB]) List.mem_cons_self
/-- Dying he stays so. -/
theorem kill_stays {x y : Ram} (s : killM.Still x y) (h : x 0x0E = 0xB) : y 0x0E = 0xB :=
  (s.2 (0x0E, .set [0xB]) (List.mem_singleton.2 rfl)).elim (fun e => Eq.trans e h) fun e => by simpa [VS.mem] using e
theorem stomp_eff {j : Foe} (d : (k.stompJ j).eff a b) : (b 0x791 = 1 ∨ b 0x791 = 2) ∧ evens.mem (a 9) = true ∧ ∀ i, i < 0x800 → i ≠ 0x791 → b i = a i := by
  have d : Did stompFam a b := by unfold Area.Hurts.stompJ stretchJoint at d; exact d
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have p := post _ (List.mem_singleton.2 rfl)
  refine ⟨?_, pre (9, evens) (by simp), fun i hi n => same i hi ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · left; simpa [VS.mem] using p
    · right; simpa [VS.mem] using p
  · simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    revert n; generalize i = j; bv_decide

/-- From in front of the loader on. -/
theorem load_part (h : r' 0x0E = 0xA) (t : Trip true true m (effs2 [(.must, factJoint A k.lim 0xAF6D sizeA, restM), (.must, k.loadJ, restM)]) x r') :
    ∃ y, m.Still x y ∧ r' 0x756 = 0 ∧ ∀ a ∈ hurtM.held, r' a = y a := by
  obtain ⟨u, v, s, ⟨d, l, hl, fact⟩, t⟩ := t.must
  obtain ⟨u', v', s', d', t⟩ := Trip.must t
  have d' : ∀ a ∈ restM.held, v' a = u' a := d'.2
  have d : v = u := d
  subst d
  have e : ∀ a ∈ restM.held, r' a = v a := fun a ha => ((t.2.1 a ha).trans (d' a ha)).trans (s'.1 a ha)
  refine ⟨v, s, ?_, fun a ha => e a (List.mem_cons_of_mem _ ha)⟩
  rw [e _ (by decide)] at h ⊢
  simp only [sizeA, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simpa [VS.mem] using fact (0x756, .set [0]) (by simp)
  · have f : (VS.set [8, 9, 0xB, 0xC]).mem (v 0x0E) = true := fact (0x0E, .set [8, 9, 0xB, 0xC]) (by simp)
    rw [h] at f; exact absurd f (by decide)
/-- Neither a power-up nor the end of the timer on the way, if `$0E` is `$A` at the end. -/
theorem late_part (h : r' 0x0E = 0xA) (hm : 0x0E ∈ m.held)
    (t : Trip true true m (effs2 [(.opt, k.powerJ, powerM), (.opt, k.forceJ, killM), (.must, factJoint A k.lim 0xAF6D sizeA, restM), (.must, k.loadJ, restM)]) x r') :
    ∃ y, m.Still x y ∧ r' 0x756 = 0 ∧ ∀ a ∈ hurtM.held, r' a = y a := by
  have force {m : Follow} {x : Ram} (t : Trip true true m (effs2 [(.opt, k.forceJ, killM), (.must, factJoint A k.lim 0xAF6D sizeA, restM), (.must, k.loadJ, restM)]) x r') :
      ∃ y, m.Still x y ∧ r' 0x756 = 0 ∧ ∀ a ∈ hurtM.held, r' a = y a := by
    rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
    · exact load_part (k := k) h t
    · obtain ⟨w, s, _, e⟩ := load_part (k := k) h t
      have c : r' 0x0E = 0xB := (e _ (by decide)).trans (kill_stays s (force_eff (k := k) d))
      rw [h] at c; exact absurd c (by decide)
  rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
  · exact force t
  · obtain ⟨w, s, _, e⟩ := force t
    have d : v 0x0E ∈ ([9, 0xC] : List UInt8) := d.1
    rw [← s.1 0x0E (by decide : (0x0E : UInt16) ∈ powerM.held), ← e _ (by decide), h] at d
    exact absurd d (by decide)

/-- From `$0E` = 8 on. -/
theorem hurt_part (h : r' 0x0E = 0xA) (e8 : x 0x0E = 8) (hm : 0x0E ∈ m.held)
    (t : Trip true true m (effs2 [(.opt, k.injureJ, hurtM), (.opt, k.powerJ, powerM), (.opt, k.forceJ, killM), (.must, factJoint A k.lim 0xAF6D sizeA, restM),
      (.must, k.loadJ, restM)]) x r') :
    ∃ a b, m.Still x a ∧ (Says byFoe a ∨ Says byElse a) ∧ Says hurtNew b ∧ (∀ i, i < 0x800 → inRanges (hurtW 0x1F5) i = false → b i = a i) ∧ r' 0x756 = 0 ∧ ∀ i ∈ hurtM.held, r' i = b i := by
  rcases Trip.opt t with t | ⟨a, b, s, d, t⟩
  · obtain ⟨y, s, _, e⟩ := late_part (k := k) h hm t
    rw [e _ (by decide), s.1 _ hm, e8] at h
    exact absurd h (by decide)
  · obtain ⟨y, s', six, e⟩ := late_part (k := k) h (by decide : (0x0E : UInt16) ∈ hurtM.held) t
    have e : ∀ i ∈ hurtM.held, r' i = b i := fun i hi => (e i hi).trans (s'.1 i hi)
    have eb := (e 0x0E (by decide)).symm.trans h
    rcases injure_eff (k := k) d with ⟨c, _⟩ | ⟨p, n, c⟩
    · have c : b 0x0E = 0xB := by simpa [VS.mem] using c (0x0E, .set [0xB]) List.mem_cons_self
      rw [eb] at c; exact absurd c (by decide)
    · exact ⟨a, b, s, p, n, c, six, e⟩

private theorem kept_in : ∀ i ∈ kept, i ∈ hurtM.held ∧ i ∈ freeM.held ∧ i < 0x800 ∧ inRanges (hurtW 0x1F5) i = false := by decide

theorem read (e8 : r 0x0E = 8) (t : Trip true true freeM (effs2 k.tailJs) r r') (h : r' 0x0E = 0xA) : Injured r r' := by
  obtain ⟨a, b, s, p, new, same, six, e⟩ := hurt_part (k := k) h e8 (by decide) t
  have one {i : UInt16} {v : UInt8} (hi : (i, VS.set [v]) ∈ hurtNew) : b i = v := by simpa [VS.mem] using new _ hi
  refine ⟨h, (e _ (by decide)).trans (one (by simp [hurtNew])), (e _ (by decide)).trans (one (by simp [hurtNew])), (e _ (by decide)).trans (one (by simp [hurtNew])),
    six, (e _ (by decide)).trans (one (by simp [hurtNew])), fun i hi => ?_, ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := kept_in i hi
    exact ((e i k1).trans (same i k3 k4)).trans (s.1 i k2)
  · rw [(e _ (by decide)).trans (same 0x791 (by decide) (by decide)), (e _ (by decide)).trans (same 0x09 (by decide) (by decide))]
    exact p.imp (fun p => by simpa [VS.mem] using p (0x791, .set [0]) (by simp [byFoe])) fun p => by simpa using mem_bytes.1 (p (9, odds) (by simp [byElse]))

/-- **Where `InjurePlayer` does nothing or is not reached, he is not hurt.** -/
theorem calm_read (e8 : r 0x0E = 8) (t : Trip true true powerM (effs2 k.calmJs) r r') : r' 0x0E ≠ 0xA := by
  have hm : (0x0E : UInt16) ∈ powerM.held := by decide
  have load {m : Follow} {x : Ram} (t : Trip true true m (effs2 [(.must, k.loadJ, powerM)]) x r') : ∃ y, m.Still x y ∧ r' 0x0E = y 0x0E := by
    obtain ⟨u, v, s, d, t⟩ := t.must
    have d : ∀ a ∈ restM.held, v a = u a := d.2
    exact ⟨u, s, (t.2.1 _ hm).trans (d _ (by decide))⟩
  have force {x : Ram} (h : x 0x0E ≠ 0xA) (t : Trip true true powerM (effs2 [(.opt, k.forceJ, killM), (.must, k.loadJ, powerM)]) x r') : r' 0x0E ≠ 0xA := by
    rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
    · obtain ⟨y, s, e⟩ := load t
      rw [e, s.1 _ hm]; exact h
    · obtain ⟨y, s, e⟩ := load t
      rw [e, kill_stays s (force_eff (k := k) d)]; decide
  rcases Trip.opt t with t | ⟨u, v, _, d, t⟩
  · exact force (by rw [e8]; decide) t
  · refine force ?_ t
    have d : v 0x0E ∈ ([9, 0xC] : List UInt8) := d.1
    intro e; rw [e] at d; exact absurd d (by decide)

/-- His place, his speeds and the screen. -/
theorem Injured.drift (h : Injured r r') : Drift r r' := by
  refine ⟨fun a ha => h.same a (by revert a; decide), .inl (h.same _ (by decide)), fun c hc => ?_⟩
  simp only [airs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact .inl (h.same _ (by decide))
  · exact .inl (h.same _ (by decide))
  · right; simp [VS.mem, h.state]
theorem Injured.speeds (h : Injured r r') : Smb.Bound.Opening33.readX r' = Smb.Bound.Opening33.readX r := by
  unfold Smb.Bound.Opening33.readX
  rw [h.same 0x57 (by decide), h.same 0x705 (by decide), h.same 0x33 (by decide), h.same 0x45 (by decide), h.same 0x700 (by decide), h.same 0x703 (by decide)]

end Smb.Level.Play.Hurt

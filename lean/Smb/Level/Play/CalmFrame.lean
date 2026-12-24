import Smb.Level.Play.SizedFrame

/-!
# A frame from normal control, with two of the frame checks

`Area.Checks.loose` is about a frame that starts in normal control (`$0E` = 8) with no timer of an interruption running (`Unjolted`), for a Mario of any size.
It asks for all of `Area.Checks`, but of the frame checks its proof uses only `h8` and `tBack`. `Area.Calm` is what it does use, and
`Area.Calm.loose` is the same theorem from that. An area that he has to cross in normal control needs no other checks.

Normal control between two frames is `Open` or `Back` (`Before`). Both are `Unjolted`: `Open` at once, since `Unjolted` is `Open` without `$756` = 0 (`Open.unjolted`),
and `Back` with `Behind58` for the place, which says that he is 58 frames behind (`Back.unjolted`). `Area.Calm.back` is the theorem for `Back` alone.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)

section
variable {A : Area} {s0 top : Nat}

/-- The checks of an area that he crosses in normal control. -/
structure Area.Calm (k : A.Kit s0 top) : Prop where
  start : A.startOk allCells = true
  gate : ∃ h, A.gateOk h allCells = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  tBack : k.tail (lastBack k.downs) (foes [0x70B] []) k.tailBack
  h8 : k.head st8 (lastBack k.downs) waiting (k.runs k.incJ k.moveJ [])

variable {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r : Ram}

theorem Area.Checks.calm (K : A.Checks k) : A.Calm k := ⟨K.start, K.gate, K.ext, K.low, K.tBack, K.h8⟩

/-- **A frame from normal control, at any size.** `Area.Checks.loose` with fewer checks. -/
theorem Area.Calm.loose (K : A.Calm k) (R : Runner k.lane N F) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ (UnjoltedOr F (n + 1) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c' := by
  have room := k.room
  have sk : Sinks c.p.ram := fun e => by rw [h.engine] at e; cases e
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have dk := k.dry _ he.ram.mem
  have kd : A.Kinds allCells st8 (0xAEF6, lastBack k.downs) waiting (k.runs k.incJ k.moveJ []) (foes [0x70B] []) k.tailBack :=
    ⟨K.start, K.gate, K.h8, K.tBack, by decide, K.ext, K.low⟩
  have H (s : Ram) (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) c.p.ram s) := Kit.loose_head R hn t T hl h dk
  obtain ⟨h1, h2⟩ := kd.route he (fun d hd => by
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, h.engine, h.timer, h.size]) (Kit.loose_needs R hn T hl h dk) fun s _ _ t => Kit.need_back hb (H s t).1
  refine ⟨h1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := h2 m c' t
  refine ⟨m1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  have k1 : Keeping waiting (k.runs k.incJ k.moveJ []) := keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move
  rcases e.ram.2 with t | ⟨s, kn, t1, t2⟩
  · refine ⟨?_, k1.trip t sk⟩
    -- the game is paused
    have q := waiting_quiet (gate_end t (by simp))
    have L : UnjoltedOr F n c'.p.ram := UnjoltedOr.drift (.inr (.inr (.inl h))) q.drift (fun a ha => q.keep a (by revert a; decide)) (.inl (q.keep _ (by decide)))
    have e8 : c'.p.ram 0x0E = 8 := (q.keep _ (by decide)).trans h.engine
    have z7 : c'.p.ram 0x747 = 0 := (q.keep _ (by decide)).trans h.timer
    rcases L with (L | L) | L | L | L
    · rw [e8] at L; cases L
    · rw [e8] at L; cases L
    · rw [e8] at L; cases L.1
    · exact ⟨.inr (.inr (.inl (L.later R hn))), (T.congr q.load).mono (by omega) (Nat.le_refl _) (by omega)⟩
    · have := L.timer; rw [z7] at this; cases this
  · obtain ⟨T1, q1, q2, q3, q4⟩ := H s t1
    exact ⟨Kit.loose_tail t2 T1 hb3 q1 q2 q3 q4 (back_zero k.downs_ok kn).2, keep_back.trip t2 (k1.trip t1 sk)⟩

/-! ## `Open` and `Back` -/

theorem Open.unjolted (h : Open F n r) (g : Hale r) (h8 : r 0x0E = 8) : Unjolted F n r := ⟨g, h8, h.timer, h.size, h.run⟩

/-- He is 58 frames behind 640 a frame. -/
def Behind58 (n : Nat) (_ : X) (p : Nat) : Prop := p + 37120 ≤ 40 * 256 + 640 * n

theorem behind58 {lane : Nat} (hN : 40 * 256 + 640 * N < 37120 + lane * 256) : Runner lane N Behind58 where
  move _ h f := by obtain ⟨d, _, hp, hd⟩ := f.succ; unfold Behind58 at *; omega
  short hn h := by unfold Behind58 at h; omega
  slow h := by unfold Behind58 at h; omega

theorem Back.unjolted (h : Back n r) (g : Hale r) (h8 : r 0x0E = 8) : Unjolted Behind58 n r := ⟨g, h8, h.timer, h.size, fun _ _ => h.pot⟩
theorem Unjolted.back (h : Unjolted Behind58 n r) : Back n r := ⟨h.run _ (.inl rfl), h.timer, h.size⟩

/-- **Whatever holds between two frames in normal control is `Unjolted`.** -/
theorem Before.unjolted (h : Before F n r) (h8 : r 0x0E = 8) : Unjolted F n r ∨ Unjolted Behind58 n r := by
  rcases h with (h | h) | h | ⟨g, (h | h | h) | h | h⟩
  · rw [h8] at h; cases h
  · rw [h8] at h; cases h
  · rw [h8] at h; cases h.1
  · rw [h8] at h; cases h.1
  · rw [h8] at h; cases h.1
  · rw [h8] at h; cases h.1
  · exact .inr (h.2.unjolted g h8)
  · exact .inl (h.2.unjolted g h8)

/-- Behind a frame he is in normal control still, or `$0E` is not 8. -/
theorem UnjoltedOr.either (h : UnjoltedOr F n r) : Unjolted F n r ∨ r 0x0E ≠ 8 := by
  rcases h with (h | h) | h | h | h
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h.1]; decide)
  · exact .inl h
  · exact .inr (by rcases h.engine with e | e | e <;> rw [e] <;> decide)

/-- **A frame from `Back`** leads to `Back`, or `$0E` is not 8. -/
theorem Area.Calm.back (K : A.Calm k) (hN : 40 * 256 + 640 * (n + 1) < 37120 + k.lane * 256) {c : Plan.Core} (he : Entry A.Between c)
    (g : Hale c.p.ram) (h8 : c.p.ram 0x0E = 8) (h : Back n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧
      ((Hale r ∧ r 0x0E = 8 ∧ Back (n + 1) r ∨ r 0x0E ≠ 8) ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c' := by
  obtain ⟨s, x⟩ := K.loose (behind58 hN) (Nat.lt_succ_self n) he (h.unjolted g h8) T hb hl
  refine ⟨s, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x m c' t
  exact ⟨m1, { e with ram := ⟨e.ram.1, ⟨e.ram.2.1.1.either.imp (fun u => ⟨u.hale, u.engine, u.back⟩) id, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
end

#print axioms Area.Calm.loose
#print axioms Area.Calm.back
end Smb.Level.Play

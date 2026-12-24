import Smb.Bound.SweepReloadAll
import Smb.Bound.SweepRun
import Smb.Bound.SweepLanding
import Smb.Level.Play.Early

/-!
# From the masks of the load to a leg

Each mask of `Reload.rows` is a source and a target of the check, so the set is closed: a handler run from one of them is
safe and returns into another, or into `Restart`, normal control. The ranks turn into a lower bound on the charges.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- Normal control at the start of 1-1 again. It is `Landing` except that nothing is said about `$765`, the coins of the
player who is not on: a second player gets the first one's there, and no bound on these is known. -/
structure Restart (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : ∃ s, Fits s c.p ∧ handed (purse s) = true
  /-- The game timer has been set. -/
  timer : c.p.ram 0x757 = 0

theorem Fits.purse {s : Node} {p : Plain} (h : Fits s p) {r : Ram} (hr : r 0x765 ≤ 0x14) (same : ∀ a, a ≠ 0x765 → r a = p.ram a) :
    Fits (Sweep.purse s) { p with ram := r } := by
  refine ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, by simp [Node.view], fun a => ?_, by simp⟩
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · simp only [List.mem_singleton, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
    exact ⟨(r 0x765).toNat, by have := UInt8.le_iff_toNat_le.1 hr; simp at this; omega, UInt8.ofNat_toNat⟩
  · have ne : a ≠ 0x765 := fun e => no (below 21) (by rw [e]; exact List.mem_singleton.2 rfl)
    show (gAt s.g a).mem (r a) = true
    rw [same a ne]; exact h.glob a

/-- With at most 20 coins there it is `Landing`. -/
theorem Restart.landing {c : Plan.Core} (h : Restart c) (coins : c.p.ram 0x765 ≤ 0x14) : Landing c := by
  obtain ⟨s, f, ok⟩ := h.fits
  exact delivers_landing _ _ h.code h.aligned (f.purse coins fun _ _ => rfl) ok

/-- The same state with other values in `$765`. -/
def withCoins (v : UInt8) (c : Plan.Core) : Plan.Core := { c with p := { c.p with ram := fun a => if a = 0x765 then v else c.p.ram a } }

/-- In any case it is `Landing` once `$765` is set to 0. -/
theorem Restart.but {c : Plan.Core} (h : Restart c) : Landing (withCoins 0 c) := by
  obtain ⟨s, f, ok⟩ := h.fits
  exact delivers_landing _ _ h.code h.aligned (f.purse (r := (withCoins 0 c).p.ram) (by simp [withCoins]) fun a ne => by simp [withCoins, ne]) ok

theorem pays_sound {rows : List Ranked} {d n : Nat} {m : Mark} (h : pays rows d m = true) {c : Plan.Core} (code : Code cart c.p)
    (al : Aligned c) (fit : Fits (entry m.node.g) c.p) (cost : m.seen = true → n = 2) (pos : 0 < n) :
    (d ≤ n ∧ Restart c) ∨ On rows (d - n) c := by
  have le : (if m.seen then 2 else 1) ≤ n := by
    cases e : m.seen
    · exact pos
    · rw [cost e]; exact Nat.le_refl 2
  simp only [pays, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  generalize (if m.seen then 2 else 1) = k at h le
  rcases h with ⟨⟨hd, hand⟩, time⟩ | h
  · exact .inl ⟨Nat.le_trans hd le, code, al, ⟨_, fit, hand⟩, fit.byte time⟩
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    obtain ⟨r, hr, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, inside] at z
    exact .inr ⟨code, al, r, hr, by omega, f.mono z.2.2⟩

def born : Area := muted early [0, 7]

theorem born_hear : hearOk born frameHints = true := by native_decide

theorem born_door : bornDoor = ⟨born.G, born.rels, born.world, born.level⟩ := rfl

/-- **One handler run from a mask.** -/
theorem row_run {rows : List Ranked} {r : Ranked} (ok : rowOk rows r = true) {c : Plan.Core} (code : Code cart c.p)
    (al : Aligned c) (fit : Fits r.2 c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → (r.1 ≤ n ∧ Restart d) ∨ On rows (r.1 - n) d := by
  unfold rowOk at ok
  split at ok
  · rename_i play
    simp only [playOk, Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => pays rows r.1 m = true) (U := fun u => sweeps (pays rows r.1) playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · refine ⟨run.1, fun n d t => ?_⟩
      obtain ⟨m, hm, cost, code', fit', al'⟩ := run.2 n d t
      exact pays_sound hm code' al' fit' cost t.pos
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [born_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        exact (hear born_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, hx.fits size f.glob⟩
  · obtain ⟨chk, post⟩ := sweeps_check ok
    constructor
    · intro δ _ t e k inside _
      subst e
      obtain ⟨safe, quiet, reg, _⟩ := handlerWith chk t code fit k inside
      exact ⟨safe, reg, quiet⟩
    · rintro n d ⟨δ, _, t, k, rfl, done, _, rfl, price⟩
      obtain ⟨_, _, _, ret⟩ := handlerWith chk t code fit k done.1
      obtain ⟨m, b⟩ := ret done.2
      refine pays_sound (post m b.mem) b.code b.aligned b.fit (fun h => ?_) (by omega)
      rcases price with x | x
      · exact (x.2 (b.price h)).elim
      · exact x.1

/-- **The load as a leg.** From a mask of rank `d`, whatever is pressed and however long it takes, every handler run is safe
until normal control, and that is at least `d` charges away. -/
theorem reload_leg (T b : Nat) : Leg pipeSpec T (fun q c => On Reload.rows (b - q) c) fun q c => b ≤ q ∧ Restart c := by
  have go {q : Nat} {c : Plan.Core} (h : On Reload.rows (b - q) c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      On Reload.rows (b - (q + n)) d ∨ (b ≤ q + n ∧ Restart d) := by
    obtain ⟨code, al, r, hr, le, fit⟩ := h
    obtain ⟨safe, step⟩ := row_run (List.all_eq_true.1 Reload.valid r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
    · exact .inr ⟨by omega, y⟩
    · exact .inl ⟨x, y, r', hr', by omega, z⟩
  exact Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (go h).1) fun _ _ n d _ h t _ => (go h).2 n d t

#print axioms reload_leg
end Smb.Bound.Sweep

import Smb.Level.Surface.LateStart
import Smb.Level.Leg

/-!
# Many frames on the surface behind the exit pipe

`late_leg`: from the first control on top of the exit pipe, every handler run is safe until Mario goes down a pipe, walks to the castle or dies
(`$0E` = 3, 5, 6), or 663 runs were not paused. At every state on the way, and at both exits, `Herd n n` holds for the number `n` of runs so far that
were not paused, and nothing alive and harmful is at pixel 3124 or more (`Roaming.short`, `Roamed.short`).

A paused run costs a charge as well but does not count in `n`, so `start + n ≤ q`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Smb.Bound Smb.Bound.Sweep

/-- Down a pipe, on the walk to the castle, or dying. -/
def Leaves (r : Ram) : Prop := r 0x0E = 3 ∨ r 0x0E = 5 ∨ r 0x0E = 6

/-- After `n` runs that were not paused. -/
structure Roamed (start n q : Nat) (c : Plan.Core) : Prop where
  clock : start + n ≤ q
  entry : Entry late.Between c
  herd : Herd n n c.p.ram

/-- The same, and he is under control or on the pole. -/
structure Roaming (start n q : Nat) (c : Plan.Core) : Prop extends Roamed start n q c where
  roam : Has stRoam c.p.ram

theorem late_task : (gAt late.G 0x746).sub (.set [0]) = true := by native_decide
theorem late_status : (gAt late.G 0x0E).sub (.set [3, 4, 5, 6, 8, 9, 0xA, 0xB, 0xC]) = true := by native_decide

/-- `stRoam` asks no more than `$0E`: the area has `$746` = 0. -/
theorem roam_or_leaves {r : Ram} (h : late.Between r) : Leaves r ∨ Has stRoam r := by
  have z := VS.sub_sound late_task (h.mem.glob 0x746)
  have s := VS.sub_sound late_status (h.mem.glob 0x0E)
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at s
  have keep (e : r 0x0E ∈ ([4, 8, 9, 0xA, 0xB, 0xC] : List UInt8)) : Has stRoam r := by
    intro d hd
    simp only [stRoam, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simpa [VS.mem] using e
    · exact z
  rcases s with e | e | e | e | e | e | e | e | e
  · exact .inl (.inl e)
  · exact .inr (keep (by rw [e]; decide))
  · exact .inl (.inr (.inl e))
  · exact .inl (.inr (.inr e))
  all_goals exact .inr (keep (by rw [e]; decide))

theorem _root_.Smb.Level.Room.Risen.roaming {start q : Nat} {c : Plan.Core} (hq : start ≤ q) (h : Risen c) : Roaming start 0 q c :=
  ⟨⟨hq, h.late, h.herd.1⟩, h.herd.2⟩

theorem Roaming.safe {start n q : Nat} {c : Plan.Core} (h : Roaming start n q c) (hn : n ≤ 5000) : Safe oneOne c :=
  (late_frame hn h.entry h.roam h.herd).1

/-- **One run**: it costs one charge, and `n` goes up by at most one. -/
theorem Roaming.next {start n q m : Nat} {c c' : Plan.Core} (h : Roaming start n q c) (hn : n ≤ 5000) (t : Tick oneOne c m c') :
    ∃ n', (n' = n ∨ n' = n + 1) ∧ Roamed start n' (q + m) c' ∧ (Leaves c'.p.ram ∨ Roaming start n' (q + m) c') := by
  obtain ⟨rfl, e⟩ := (late_frame hn h.entry h.roam h.herd).2 m c' t
  have hq := h.clock
  have fin {n' : Nat} (R : Roamed start n' (q + 1) c') : Roamed start n' (q + 1) c' ∧ (Leaves c'.p.ram ∨ Roaming start n' (q + 1) c') :=
    ⟨R, (roam_or_leaves e.ram.1).imp id fun s => ⟨R, s⟩⟩
  rcases e.ram.2 with s | s
  · exact ⟨n, .inl rfl, fin ⟨by omega, { e with ram := e.ram.1 }, h.herd.same fun a ha => s a (headKept_all ha)⟩⟩
  · exact ⟨n + 1, .inr rfl, fin ⟨by omega, { e with ram := e.ram.1 }, s⟩⟩

/-- Nothing alive and harmful is where a contact at pixel 3140 needs it. -/
theorem Roamed.short {start n q : Nat} {c : Plan.Core} (h : Roamed start n q c) (hn : n ≤ 663) (k : Foe) (on : c.p.ram k.on ≠ 0)
    (bad : c.p.ram k.kind ∉ harmless) (live : c.p.ram k.state &&& 0x20 = 0) : foeSpot c.p.ram k < 3124 := h.herd.short hn k on bad live

/-- The ends of the leg: he leaves, or `N` runs were not paused. -/
def LateEnd (start N : Nat) : Cls := fun q c => ∃ n, n ≤ N ∧ Roamed start n q c ∧ (Leaves c.p.ram ∨ n = N ∧ Has stRoam c.p.ram)

/-- The leg from any roaming state, for up to 5001 runs. -/
theorem roam_leg {N : Nat} (hN : N ≤ 5001) (T start : Nat) :
    Leg oneOne T (fun q c => ∃ n, n < N ∧ Roaming start n q c) (LateEnd start N) := by
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ ⟨n, lt, h⟩ => h.safe (by omega)) fun q c m c' _ ⟨n, lt, h⟩ t _ => ?_
  obtain ⟨n', le, R, s⟩ := h.next (by omega) t
  rcases s with s | s
  · exact .inr ⟨n', by omega, R, .inl s⟩
  · by_cases e : n' < N
    · exact .inl ⟨n', e, s⟩
    · exact .inr ⟨n', by omega, R, .inr ⟨by omega, s.roam⟩⟩

/-- **From the first control on the surface**, until he leaves or 663 runs were not paused. -/
theorem late_leg (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Risen c) (LateEnd start 663) :=
  (roam_leg (by decide) T start).mono (fun _ _ h => ⟨0, by decide, h.2.roaming h.1⟩) fun _ _ _ h => h

/-- **Every state on the way**: `Herd n n` with `n` at most the charges since the start, and nothing alive and harmful at pixel 3124 or more. -/
theorem late_path {start q₀ q : Nat} {c₀ c : Plan.Core} (hq : start ≤ q₀) (h : Risen c₀) (p : Until oneOne (LateEnd start 663) q₀ c₀ q c) :
    ∃ n, n ≤ 663 ∧ Roamed start n q c ∧ ∀ k : Foe, c.p.ram k.on ≠ 0 → c.p.ram k.kind ∉ harmless → c.p.ram k.state &&& 0x20 = 0 →
      foeSpot c.p.ram k < 3124 := by
  have key : (∃ n, n < 663 ∧ Roaming start n q c) ∨ LateEnd start 663 q c := by
    induction p with
    | start => exact .inl ⟨0, by decide, h.roaming hq⟩
    | @tick q n c c' p hne t ih =>
      have r : ∃ n, n < 663 ∧ Roaming start n q c := by
        rcases hne with e | hne
        · rcases p with _ | ⟨p, _, t'⟩
          · exact ⟨0, by decide, h.roaming hq⟩
          · have := p.le; have := t'.pos; omega
        · exact ih.resolve_right hne
      obtain ⟨n, lt, r⟩ := r
      obtain ⟨n', le, R, s⟩ := r.next (by omega) t
      rcases s with s | s
      · exact .inr ⟨n', by omega, R, .inl s⟩
      · by_cases e : n' < 663
        · exact .inl ⟨n', e, s⟩
        · exact .inr ⟨n', by omega, R, .inr ⟨by omega, s.roam⟩⟩
  rcases key with ⟨n, lt, r⟩ | ⟨n, le, r, _⟩
  · exact ⟨n, by omega, r.toRoamed, fun k => r.toRoamed.short (by omega) k⟩
  · exact ⟨n, le, r, fun k => r.short le k⟩

#print axioms roam_or_leaves
#print axioms Roaming.next
#print axioms late_leg
#print axioms late_path
end Smb.Level.Surface

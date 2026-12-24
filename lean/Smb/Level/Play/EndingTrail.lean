import Smb.Level.Play.EndingModes
import Smb.Level.Play.Lead

/-!
# Reading a trail with small tables

`Has C H b r`: the cells `C` hold in `r`, and the cells `H` are as in `b`. `Follow.carries` and `carriesFam` check that a mode and a
family of cases keep this, or lead from one such description to another.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def Has (C : Cells) (H : List UInt16) (b r : Ram) : Prop := (∀ d ∈ C, d.2.mem (r d.1) = true) ∧ ∀ a ∈ H, r a = b a

theorem Has.rfl' {C : Cells} {H : List UInt16} {r : Ram} (h : ∀ d ∈ C, d.2.mem (r d.1) = true) : Has C H r r := ⟨h, fun _ _ => rfl⟩

def _root_.Smb.Sum.Follow.carries (m : Follow) (C : Cells) (H : List UInt16) : Bool :=
  !m.solo && C.all (fun d => m.held.contains d.1 || m.loose.any fun e => e.1 == d.1 && e.2.sub d.2) && H.all m.held.contains

theorem carry {m : Follow} {C : Cells} {H : List UInt16} (hc : m.carries C H = true) {b x y : Ram} (s : m.Still x y) (h : Has C H b x) :
    Has C H b y := by
  simp only [Follow.carries, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hc
  refine ⟨fun d hd => ?_, fun a ha => (s.1 a (hc.2 a ha)).trans (h.2 a ha)⟩
  rcases hc.1.2 d hd with k | ⟨e, he, e1, e2⟩
  · rw [s.1 _ k]; exact h.1 d hd
  · rcases s.2 e he with k | k
    · rw [← e1, k, e1]; exact h.1 d hd
    · rw [← e1]; exact VS.sub_sound e2 k

/-- From `C` to `C'`, with `H` kept. -/
def carriesFam (fam : List Family) (C C' : Cells) (H : List UInt16) : Bool :=
  fam.all fun F => H.all (fun a => decide (a < 0x800) && !inRanges F.writes a) && F.cases.all fun q => q.posts.all fun l =>
    C'.all fun d => (decide (d.1 < 0x800) && !inRanges F.writes d.1 && C.any fun e => e.1 == d.1 && e.2.sub d.2) ||
      l.any fun e => e.1 == d.1 && e.2.sub d.2

theorem carry_fam {fam : List Family} {C C' : Cells} {H : List UInt16} (hc : carriesFam fam C C' H = true) {b x y : Ram} (s : Did fam x y)
    (h : Has C H b x) : Has C' H b y := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := s
  simp only [carriesFam, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at hc
  obtain ⟨h1, h2⟩ := hc F hF
  refine ⟨fun d hd => ?_, fun a ha => (same a (h1 a ha).1 (h1 a ha).2).trans (h.2 a ha)⟩
  rcases h2 q hq l hl d hd with ⟨⟨k1, k2⟩, e, he, e1, e2⟩ | ⟨e, he, e1, e2⟩
  · rw [same _ k1 k2, ← e1]; exact VS.sub_sound e2 (h.1 e he)
  · rw [← e1]; exact VS.sub_sound e2 (post e he)

/-! ## Splitting a trail -/

theorem carries_solo {m : Follow} {C : Cells} {H : List UInt16} (h : m.carries C H = true) : m.solo = false := by
  simp only [Follow.carries, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

abbrev Effs := List ((Ram → Ram → Prop) × Follow)

/-- Through the first cuts `es`, which keep `Q`, and on from there. -/
theorem Trail.phase {Q : Ram → Prop} : ∀ {es fs : Effs} {m : Follow} {r r' : Ram},
    (∀ m' ∈ m :: es.map (·.2), m'.solo = false ∧ ∀ x y, m'.Still x y → Q x → Q y) → (∀ e ∈ es, ∀ x y, e.1 x y → Q x → Q y) → Q r →
    Trail m (es ++ fs) r r' → ∃ x, ∃ m' ∈ m :: es.map (·.2), Q x ∧ Trail m' fs x r'
  | [], _, m, r, _, _, _, q, t => ⟨r, m, List.mem_cons_self, q, t⟩
  | e :: es, fs, m, r, r', hm, he, q, t => by
    rcases t with t | ⟨a, b, s, k, t⟩
    · rw [(hm m List.mem_cons_self).1] at t
      obtain ⟨x, m', h1, h2, h3⟩ := Trail.phase (es := es) (fun m' h => hm m' (by
        rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) (fun e' h => he e' (List.mem_cons_of_mem _ h)) q t
      refine ⟨x, m', ?_, h2, h3⟩
      rcases List.mem_cons.1 h1 with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · obtain ⟨x, m', h1, h2, h3⟩ := Trail.phase (es := es) (fun m' h => hm m' (List.mem_cons_of_mem _ h))
        (fun e' h => he e' (List.mem_cons_of_mem _ h)) (he e List.mem_cons_self a b k ((hm m List.mem_cons_self).2 _ _ s q)) t
      exact ⟨x, m', List.mem_cons_of_mem _ h1, h2, h3⟩

/-- The same with the modes and effects given by tables. -/
theorem Trail.pass {A : Area} {js : List (Joint A)} {M m : Follow} {C : Cells} {H : List UInt16} {fs : Effs} {b r r' : Ram}
    (hm : m.carries C H = true) (hM : M.carries C H = true) (he : ∀ j ∈ js, ∀ x y, j.eff x y → Has C H b x → Has C H b y)
    (q : Has C H b r) (t : Trail m (effsOf (js.map (·, M)) ++ fs) r r') : ∃ x, ∃ m', (m' = m ∨ m' = M) ∧ Has C H b x ∧ Trail m' fs x r' := by
  have mods : ∀ m' ∈ m :: (effsOf (js.map (·, M))).map (·.2), m' = m ∨ m' = M := by
    intro m' h
    rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · simp only [effsOf, List.map_map, List.mem_map, Function.comp] at h
      obtain ⟨_, _, h⟩ := h; exact .inr h.symm
  obtain ⟨x, m', h1, h2, h3⟩ := Trail.phase (Q := Has C H b) (fun m' h => by
      rcases mods m' h with rfl | rfl
      · exact ⟨carries_solo hm, fun _ _ s => carry hm s⟩
      · exact ⟨carries_solo hM, fun _ _ s => carry hM s⟩) (fun e h => by
      simp only [effsOf, List.map_map, List.mem_map, Function.comp] at h
      obtain ⟨j, hj, rfl⟩ := h; exact he j hj) q t
  exact ⟨x, m', mods m' h1, h2, h3⟩

/-- Cuts that find what `Q` rules out are not passed from `Q`. -/
theorem Trail.barred {Q : Ram → Prop} {M : Follow} (hs : M.solo = false) (hM : ∀ x y, M.Still x y → Q x → Q y) :
    ∀ {es fs : Effs} {r r' : Ram}, (∀ e ∈ es, ∀ x y, e.1 x y → Q x → False) → Q r → Trail M (es ++ fs) r r' → Trail M fs r r'
  | [], _, _, _, _, _, t => t
  | e :: es, fs, r, r', he, q, t => by
    rcases t with t | ⟨a, b, s, k, _⟩
    · rw [hs] at t
      exact Trail.barred hs hM (fun e' h => he e' (List.mem_cons_of_mem _ h)) q t
    · exact (he e List.mem_cons_self a b k (hM _ _ s q)).elim

end Smb.Level.Play

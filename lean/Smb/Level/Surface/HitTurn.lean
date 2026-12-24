import Smb.Level.Surface.HitLive
import Smb.Level.Surface.HitDead0
import Smb.Level.Surface.HitDead1A
import Smb.Level.Surface.HitDead1B
import Smb.Level.Surface.HitDead1C
import Smb.Level.Surface.HitOut1

/-! # The whole turn of slot 0 or 1: under control (`turn_ctrl`) and out of it (`turn_out`) -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

theorem Out.has {r : Ram} (h : Out r) : Has outC r := fun d hd => by rw [List.mem_singleton.1 hd]; exact h

/-- An empty slot, and one with the star flag. -/
theorem still_turn {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} {q : Cells} (hq : q ∈ [offC k, flagC k]) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Has q c.p.ram) (f : ∀ r, Has q r → Walker (n + 1) r k) : Thru late.spec V c (Turned k n c.p.ram) := by
  refine (still_by ((by decide : ∀ k ∈ ([0, 1] : List Foe), k ∈ ([0, 1, 2, 3, 4] : List Foe)) k hk) hq h t w).mono ?_
  rintro c' ⟨h', t', w', same⟩
  have sub {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a =>
      (his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)).contains a) = true) :
      ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := fun k =>
        his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) hl hk ha)
  have wh := sub (l := fun k => wholeOf (1 - k)) (by native_decide)
  exact ⟨h', t', f _ w', fun e => by subst e; exact wh, fun _ w => w.same wh, sub (l := fun _ => saved ++ looks) (by native_decide),
    .inr (.inl (sub (l := fun _ => his) (by native_decide)))⟩

/-- A defeated goomba. `l`: what the check knows of him. -/
theorem dead_turn {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} {l : Cells} (h0 : k = 0 → dead0 l = true) (h1 : k = 1 → ∀ q : Cls, dead1 l q = true)
    {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c) (t : Has (turnC k) c.p.ram) (w : Has (deadC k) c.p.ram) (o : Walker m c.p.ram (1 - k)) (hl : Has l c.p.ram) :
    Thru late.spec V c (Turned k n c.p.ram) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine (across (h0 rfl) (by native_decide) (List.mem_singleton.2 rfl) h ((hl.app w).app t).sort).mono ?_
    rintro c' ⟨h', ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (bodyStack ++ looks ++ wholeOf 1)).contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    refine ⟨h', post.right, ?_, fun _ => s (by native_decide), fun _ w => Walker.same (k := 1) w (s (by native_decide)), s (by native_decide), .inr (.inl (s (by native_decide)))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl
    · exact .off post.left
    · exact .dead post.left
  · obtain ⟨q, z⟩ := Walker.cls (k := 0) o
    refine (across (h1 rfl q) (by native_decide) (List.mem_singleton.2 rfl) h (((hl.app w).app z).app t).sort).mono ?_
    rintro c' ⟨h', ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (bodyStack ++ looks ++ lookOf 0 ++ placeOf 0)).contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    have wk {p : Cells} (hp : Has (p ++ q.cells 0) c'.p.ram) (f : Has p c'.p.ram → Walker (n + 1) c'.p.ram 1) : Turned 1 n c.p.ram c' :=
      ⟨h', post.right, f hp.left, fun e => absurd e (by decide), fun _ w => Walker.like (k := 0) w (s (by native_decide)) z hp.right id, s (by native_decide),
        .inr (.inl (s (by native_decide)))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl
    · exact wk post.left .off
    · exact wk post.left .dead

/-- Into `$C8E0`. -/
theorem into {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c) (t : Has (turnC k) c.p.ram) (w : Has (liveC k) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xC8E0 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ (∀ a ∈ ownAll.held, c'.p.ram a = c.p.ram a) ∧
      ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
  (way (List.all_eq_true.1 own_in k hk) h (w.app t)).mono fun _ ⟨h', t', kept, s⟩ => ⟨h', Has.unsort (l := backC ++ turnC k) t' (turn_plain2 hk), kept, s⟩

/-- `Turned` since `$AF05`. -/
theorem Turned.since {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} {r r1 : Ram} {c : Plan.Core} (T : Turned k n r1 c) (e : ∀ a ∈ ownAll.held, r1 a = r a)
    (s : ∀ a ∈ saved, r1 a = r a) : Turned k n r c := by
  have k1 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => ownAll.held.contains a) = true) :
      ∀ a ∈ l k, r1 a = r a := fun a ha => e a (mem_ofs (m := fun _ => ownAll.held) hl hk ha)
  have wo := k1 (l := fun k => wholeOf (1 - k)) (by native_decide)
  have wk := k1 (l := wholeOf) (by native_decide)
  have hs := k1 (l := fun _ => his) (by native_decide)
  refine ⟨T.here, T.tl, T.self, fun e0 a ha => (T.one e0 a ha).trans (wo a (by subst e0; exact ha)), fun m w => T.other m (w.same wo), fun a ha => (T.kept a ha).trans ?_, ?_⟩
  · exact (List.mem_append.1 ha).elim (s a) (k1 (l := fun _ => looks) (by native_decide) a)
  · rcases T.fate with f | f | ⟨nd, st, d, d'⟩
    · exact .inl f
    · exact .inr (.inl fun a ha => (f a ha).trans (hs a ha))
    · exact .inr (.inr ⟨fun q => nd (Downed.same q wk), st.congr hs fun _ _ => rfl, d, fun q => d' (Downed.same q wo)⟩)

/-- **The turn under control.** -/
theorem turn_ctrl {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : c.p.ram 0x0E = 8)
    (q : c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ c.p.ram 0x9F = 0xFC) ∨ Downed k c.p.ram) : Thru late.spec V c (Turned k n c.p.ram) := by
  cases w with
  | off w => exact still_turn hk List.mem_cons_self h t w fun _ => .off
  | flag w => exact still_turn hk (List.mem_cons_of_mem _ List.mem_cons_self) h t w fun _ => .flag
  | dead w =>
    obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high k))
    refine dead_turn hk (l := ctrlC ++ [(Foe.high k, highs b)]) (fun e => ?_) (fun e u => ?_) h t w o ((ctrl_has z).app fun d hd => by rw [List.mem_singleton.1 hd]; exact e)
    · subst e; exact List.all_eq_true.1 ctrl_dead0 b (three b)
    · subst e
      match b with
      | 0 => exact List.all_eq_true.1 ctrl_dead1_0 u u.mem_all
      | 1 => exact List.all_eq_true.1 ctrl_dead1_1 u u.mem_all
      | 2 => exact List.all_eq_true.1 ctrl_dead1_2 u u.mem_all
  | live w p =>
    refine (into hk h t w).bind fun c1 ⟨h1, t1, e1, s1⟩ => ?_
    have k1 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => ownAll.held.contains a) = true) :
        ∀ a ∈ l k, c1.p.ram a = c.p.ram a := fun a ha => e1 a (mem_ofs (m := fun _ => ownAll.held) hl hk ha)
    have hs := k1 (l := fun _ => his) (by native_decide)
    refine (live_by hk hn h1 t1 ((hs _ (by decide)).trans z) (w.same fun d hd => k1 (l := fun k => (liveC k).map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd))
      (p.same (k1 (l := placeOf) (by native_decide))) (o.same (k1 (l := fun k => wholeOf (1 - k)) (by native_decide))) ?_).mono fun c' T => T.since hk e1 s1
    rw [hs _ (by decide), hs _ (by decide)]
    exact q.imp_right (·.imp_right fun d => Downed.same d (k1 (l := wholeOf) (by native_decide)))

/-! ## Out of control -/

theorem out_dead1_all (q : Cls) : dead1 outC q = true := by
  cases q
  · exact List.all_eq_true.1 out_dead1 _ (by simp)
  · exact List.all_eq_true.1 out_dead1 _ (by simp)
  · exact List.all_eq_true.1 out_dead1 _ (by simp)
  · exact out_dead1_live
theorem out_live1_all (q : Cls) : ∃ hints, outLive1 hints q = true := by
  cases q
  · exact ⟨_, List.all_eq_true.1 out_live1 _ (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 out_live1 _ (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 out_live1 _ (by simp)⟩
  · exact ⟨_, out_live1_live⟩

theorem out_live {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (w : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : Out c.p.ram) :
    Thru late.spec V c (Turned k n c.p.ram) := by
  have hk' := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl
  · refine (across out_live0 (by native_decide) (List.mem_singleton.2 rfl) h ((z.has.app w).app t.right).sort).bind ?_
    rintro c2 ⟨h2, ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (turnStack ++ placeOf 0 ++ looks ++ wholeOf 1)).contains a) = true) : ∀ a ∈ l, c2.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    refine rest_turn hk hn h2 ((t.left.same fun d hd => s (l := backC.map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)).app post.right) (s (by native_decide))
      (fun _ => s (by native_decide)) (fun _ w => Walker.same (k := 1) w (s (by native_decide))) ?_ (p.same (s (by native_decide))) (.inr (s (by native_decide)))
    have pl := post.left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl
    · exact .inl pl
    · exact .inr (.inr pl)
    · exact .inr (.inl pl)
  · obtain ⟨q, zc⟩ := Walker.cls (k := 0) o
    obtain ⟨hints, hp⟩ := out_live1_all q
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h (((z.has.app w).app zc).app t.right).sort).bind ?_
    rintro c2 ⟨h2, ⟨l1, hl1, post⟩, same⟩
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.1 hl1
    have s {l : List UInt16} (hs : (l.all fun a => (his ++ (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1)).contains a) = true) : ∀ a ∈ l, c2.p.ram a = c.p.ram a :=
      fun a ha => same a (mem_of hs ha)
    have go {x : Cells} (hx : Has (x ++ q.cells 0) c2.p.ram) (cl : Has x c2.p.ram → Has (offC 1) c2.p.ram ∨ Has (deadC 1) c2.p.ram ∨ Has (liveC 1) c2.p.ram) :
        Thru late.spec V c2 (Turned 1 n c.p.ram) :=
      rest_turn hk hn h2 ((t.left.same fun d hd => s (l := backC.map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd)).app post.right) (s (by native_decide))
        (fun e => absurd e (by decide)) (fun _ w => Walker.like (k := 0) w (s (by native_decide)) zc hx.right id) (cl hx.left) (p.same (s (by native_decide)))
        (.inr (s (by native_decide)))
    have pl := post.left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with rfl | rfl | rfl
    · exact go pl .inl
    · exact go pl fun h => .inr (.inr h)
    · exact go pl fun h => .inr (.inl h)

/-- **The turn when he is out of control**: he stays that. -/
theorem turn_out {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n m : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) (o : Walker m c.p.ram (1 - k)) (z : Out c.p.ram) :
    Thru late.spec V c (Turned k n c.p.ram) := by
  cases w with
  | off w => exact still_turn hk List.mem_cons_self h t w fun _ => .off
  | flag w => exact still_turn hk (List.mem_cons_of_mem _ List.mem_cons_self) h t w fun _ => .flag
  | dead w => exact dead_turn hk (fun _ => out_dead0) (fun _ => out_dead1_all) h t w o z.has
  | live w p =>
    refine (into hk h t w).bind fun c1 ⟨h1, t1, e1, s1⟩ => ?_
    have k1 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => ownAll.held.contains a) = true) :
        ∀ a ∈ l k, c1.p.ram a = c.p.ram a := fun a ha => e1 a (mem_ofs (m := fun _ => ownAll.held) hl hk ha)
    exact (out_live hk hn h1 t1 (w.same fun d hd => k1 (l := fun k => (liveC k).map (·.1)) (by native_decide) _ (List.mem_map_of_mem hd))
      (p.same (k1 (l := placeOf) (by native_decide))) (o.same (k1 (l := fun k => wholeOf (1 - k)) (by native_decide)))
      (z.of (.inl (k1 (l := fun _ => his) (by native_decide) _ (by decide))))).mono fun c' T => T.since hk e1 s1

#print axioms turn_ctrl
#print axioms turn_out
end Smb.Level.Surface.Hits

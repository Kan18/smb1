import Smb.Level.Surface.HitTurn
import Smb.Level.Surface.HitFire
import Smb.Level.Surface.HitPowerRun

/-!
# The fireballs and the six turns, under control at `$AEF6`

`Struck1`, `Struck2`: one stomp and two in this frame. `After` says what the six turns may have done to him since `r0`.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

/-- `v` stomps: he was coming down with none before, and now goes up at `$FC`. -/
structure Stomped (v : UInt8) (r0 r : Ram) : Prop where
  rest : ∀ a ∈ rest, r a = r0 a
  up : r 0x9F = 0xFC
  count : r 0x791 = v
  none : r0 0x791 = 0
  down : 1 ≤ r0 0x9F ∧ r0 0x9F < 0x80

/-- Behind slot 0's turn. -/
def Between (r0 r : Ram) : Prop :=
  Out r ∨ ((∀ a ∈ his, r a = r0 a) ∧ (r0 0x791 = 0 ∨ Downed 1 r)) ∨ (Stomped 1 r0 r ∧ Downed 0 r)
/-- Behind slot 1's turn, and to the end of the frame. -/
def After (r0 r : Ram) : Prop :=
  Out r ∨ (∀ a ∈ his, r a = r0 a) ∨ Stomped 1 r0 r ∨ (Stomped 2 r0 r ∧ Downed 0 r ∧ Downed 1 r)

def foes : List UInt16 := wholeOf 0 ++ wholeOf 1

theorem Stomped.same {v : UInt8} {r0 r r' : Ram} (h : Stomped v r0 r) (e : ∀ a ∈ his, r' a = r a) : Stomped v r0 r' :=
  ⟨fun a ha => (e a (mem_of (by native_decide) ha)).trans (h.rest a ha), (e _ (by decide)).trans h.up, (e _ (by decide)).trans h.count, h.none, h.down⟩
theorem Between.same {r0 r r' : Ram} (h : Between r0 r) (e : ∀ a ∈ his ++ foes, r' a = r a) : Between r0 r' := by
  have e1 : ∀ a ∈ his, r' a = r a := fun a ha => e a (List.mem_append_left _ ha)
  have z : ∀ a ∈ wholeOf 0, r' a = r a := fun a ha => e a (List.mem_append_right _ (List.mem_append_left _ ha))
  have o : ∀ a ∈ wholeOf 1, r' a = r a := fun a ha => e a (List.mem_append_right _ (List.mem_append_right _ ha))
  rcases h with h | ⟨h, d⟩ | ⟨h, d⟩
  · exact .inl (h.of (.inl (e1 _ (by decide))))
  · exact .inr (.inl ⟨fun a ha => (e1 a ha).trans (h a ha), d.imp_right fun d => Downed.same d o⟩)
  · exact .inr (.inr ⟨h.same e1, Downed.same d z⟩)
theorem After.same {r0 r r' : Ram} (h : After r0 r) (e : ∀ a ∈ his ++ foes, r' a = r a) : After r0 r' := by
  have e1 : ∀ a ∈ his, r' a = r a := fun a ha => e a (List.mem_append_left _ ha)
  have z : ∀ a ∈ wholeOf 0, r' a = r a := fun a ha => e a (List.mem_append_right _ (List.mem_append_left _ ha))
  have o : ∀ a ∈ wholeOf 1, r' a = r a := fun a ha => e a (List.mem_append_right _ (List.mem_append_right _ ha))
  rcases h with h | h | h | ⟨h, d, d'⟩
  · exact .inl (h.of (.inl (e1 _ (by decide))))
  · exact .inr (.inl fun a ha => (e1 a ha).trans (h a ha))
  · exact .inr (.inr (.inl (h.same e1)))
  · exact .inr (.inr (.inr ⟨h.same e1, Downed.same d z, Downed.same d' o⟩))
/-- He is under control as at the start, or out of it. -/
theorem After.either {r0 r : Ram} (h : After r0 r) : Out r ∨ (r 0x0E = r0 0x0E ∧ r 0x70B = r0 0x70B) := by
  rcases h with h | h | h | ⟨h, _⟩
  · exact .inl h
  · exact .inr ⟨h _ (by decide), h _ (by decide)⟩
  · exact .inr ⟨h.rest _ (by decide), h.rest _ (by decide)⟩
  · exact .inr ⟨h.rest _ (by decide), h.rest _ (by decide)⟩

/-- `Goes`, and `S` of the RAM. -/
structure With (S : Ram → Prop) (pc : UInt16) (x : VS) (tl : Cells) (n0 n1 : Nat) (r : Ram) (c : Plan.Core) : Prop extends Goes pc x tl n0 n1 r c where
  him : S c.p.ram

/-! ## The fireballs -/

theorem fire_all (p q : Cls) : fireOk p q = true := by
  cases p
  · exact List.all_eq_true.1 fire_off q q.mem_all
  · exact List.all_eq_true.1 fire_flag q q.mem_all
  · exact List.all_eq_true.1 fire_dead q q.mem_all
  · exact List.all_eq_true.1 fire_live q q.mem_all

theorem downed_kin {k : Foe} {r : Ram} (d : Downed k r) : ∃ q ∈ Kin.calm, Has (q.cells k) r := by
  rcases d with d | d | d | d
  · exact ⟨.off, by decide, d⟩
  · exact ⟨.flag, by decide, d⟩
  · exact ⟨.dead, by decide, d⟩
  · exact ⟨.flat, by decide, d⟩
theorem Kin.hit_calm : ∀ q ∈ Kin.calm, ∀ p ∈ q.hit, p ≠ .live ∧ (p = .live ∨ p = .flat → q = .live ∨ q = .flat) := by decide

/-- In front of the turns: his cells, and with `$791` = 1 nobody to stomp. -/
def Front (r0 r : Ram) : Prop := (∀ a ∈ his, r a = r0 a) ∧ (r0 0x791 = 0 ∨ (r0 0x791 = 1 ∧ Downed 0 r ∧ Downed 1 r))

theorem fire_by {n0 n1 : Nat} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (q : c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ Downed 0 c.p.ram ∧ Downed 1 c.p.ram)) :
    Thru late.spec V c (With (Front c.p.ram) 0xAF01 .top bodyC n0 n1 c.p.ram) := by
  have go {ps qs : List Cells} {pre0 pre1 : Cells} {N : Ram → Prop}
      (hp : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9 (famOf (his ++ fireKept)
        [tailCase bodyC (pre0 ++ pre1) (ps.flatMap fun p => qs.map fun q => p ++ q)]) = true) (h0 : Has pre0 c.p.ram) (h1 : Has pre1 c.p.ram)
      (f0 : ∀ p ∈ ps, ∀ r', (∀ a ∈ placeOf 0, r' a = c.p.ram a) → Has p r' → Walker n0 r' 0)
      (f1 : ∀ p ∈ qs, ∀ r', (∀ a ∈ placeOf 1, r' a = c.p.ram a) → Has p r' → Walker n1 r' 1)
      (g : ∀ p ∈ ps, ∀ q ∈ qs, ∀ r', Has p r' → Has q r' → N r') :
      Thru late.spec V c fun c' => Goes 0xAF01 .top bodyC n0 n1 c.p.ram c' ∧ (∀ a ∈ his, c'.p.ram a = c.p.ram a) ∧ N c'.p.ram := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h ((h0.app h1).app b).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨p', hp', hl'⟩ := List.mem_flatMap.1 hl'
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl'
    have m {l : List UInt16} (hl : (l.all fun a => fireKept.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha =>
      same a (List.mem_append_right _ (mem_of hl ha))
    exact ⟨⟨h', post.right, H.looks (m (by native_decide)) (f0 p' hp' _ (m (by native_decide)) post.left.left) (f1 q' hq' _ (m (by native_decide)) post.left.right),
      m (by native_decide)⟩, fun a ha => same a (List.mem_append_left _ ha), g p' hp' q' hq' _ post.left.left post.left.right⟩
  rcases q with q | ⟨q, d0, d1⟩
  · obtain ⟨p, hp⟩ := H.zero.cls
    obtain ⟨q', hq⟩ := H.one.cls
    have hit {p p' : Cls} (h : p' ∈ p.hit) (e : p' = .live) : p = .live := by subst e; cases p <;> simp_all [Cls.hit]
    have hf := fire_all p q'
    unfold fireOk at hf
    refine (go (ps := p.hit.map fun p => p.cells 0) (qs := q'.hit.map fun q => q.cells 1) (N := fun _ => True) (by simpa only [List.flatMap_map, List.map_map, Function.comp_def] using hf)
      hp hq ?_ ?_ fun _ _ _ _ _ _ _ => True.intro).mono fun c' ⟨g, s, _⟩ => ⟨g, s, .inl q⟩
    · rintro _ hl r' e h
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hl
      exact H.zero.like e hp h (hit hp')
    · rintro _ hl r' e h
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hl
      exact H.one.like e hq h (hit hp')
  · obtain ⟨p, cp, hp⟩ := downed_kin d0
    obtain ⟨q', cq, hq⟩ := downed_kin d1
    have hf := List.all_eq_true.1 (List.all_eq_true.1 fire_down p cp) q' cq
    unfold fireDown at hf
    refine (go (ps := p.hit.map fun p => p.cells 0) (qs := q'.hit.map fun q => q.cells 1) (N := fun r => Downed 0 r ∧ Downed 1 r)
      (by simpa only [List.flatMap_map, List.map_map, Function.comp_def] using hf) hp hq ?_ ?_ ?_).mono fun c' ⟨g, s, d⟩ => ⟨g, s, .inr ⟨q, d⟩⟩
    · rintro _ hl r' e h
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hl
      exact Walker.alike (k := 0) H.zero e hp h (Kin.hit_calm p cp p' hp').2
    · rintro _ hl r' e h
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hl
      exact Walker.alike (k := 1) H.one e hq h (Kin.hit_calm q' cq p' hp').2
    · rintro _ hl _ hl' r' h h'
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hl
      obtain ⟨p2, hp2, rfl⟩ := List.mem_map.1 hl'
      exact ⟨Kin.downed (k := 0) h (Kin.hit_calm p cp p' hp').1, Kin.downed (k := 1) h' (Kin.hit_calm q' cq p2 hp2).1⟩

/-! ## The slots 0 and 1 -/

theorem Goes.turned0 {n0 n1 : Nat} {r : Ram} {c c' : Plan.Core} (g : Goes 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 r c) (T : Turned 0 n0 c.p.ram c') :
    Goes 0xAF08 (.set [(0 : Foe).x]) (turnC 0) (n0 + 1) n1 r c' :=
  ⟨T.here, T.tl, g.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) T.self (T.other _ g.herd.one),
    fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g.same a ha)⟩
theorem Goes.turned1 {n0 n1 : Nat} {r : Ram} {c c' : Plan.Core} (g : Goes 0xAF05 (.set [(1 : Foe).x]) (turnC 1) n0 n1 r c) (T : Turned 1 n1 c.p.ram c') :
    Goes 0xAF08 (.set [(1 : Foe).x]) (turnC 1) n0 (n1 + 1) r c' :=
  ⟨T.here, T.tl, g.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) (T.other _ g.herd.zero) T.self,
    fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g.same a ha)⟩

theorem slot0 {n0 n1 : Nat} (h0 : n0 ≤ 5000) {r r0 : Ram} (z : r0 0x0E = 8) {c : Plan.Core} (g : With (Front r0) 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 r c) :
    Thru late.spec V c (With (Between r0) 0xAF08 (.set [(0 : Foe).x]) (turnC 0) (n0 + 1) n1 r) := by
  obtain ⟨g, e, q⟩ := g
  have e9 := e 0x791 (by decide)
  refine (turn_ctrl (k := 0) (by decide) h0 g.here g.tl g.herd.zero g.herd.one ((e _ (by decide)).trans z)
    (q.imp e9.trans fun q => .inr q.2.1)).mono fun c' T => ⟨Goes.turned0 g T, ?_⟩
  rcases T.fate with f | f | ⟨nd, ⟨s1, s2, s3, s4⟩, d, _⟩
  · exact .inl f
  · exact .inr (.inl ⟨fun a ha => (f a ha).trans (e a ha), q.imp_right fun q => Downed.same q.2.2 (T.one rfl)⟩)
  · have q : r0 0x791 = 0 := q.resolve_right fun q => nd q.2.1
    rw [e9, q, e _ (by decide)] at s4
    exact .inr (.inr ⟨⟨fun a ha => (s1 a ha).trans (e a (mem_of (by native_decide) ha)), s2, by rw [s3, e9, q]; rfl, q,
      (s4.resolve_right fun s => absurd s.1 (by decide)).2⟩, d⟩)

theorem slot1 {n0 n1 : Nat} (h1 : n1 ≤ 5000) {r r0 : Ram} (z : r0 0x0E = 8) {c : Plan.Core} (g : With (Between r0) 0xAF05 (.set [(1 : Foe).x]) (turnC 1) n0 n1 r c) :
    Thru late.spec V c (With (After r0) 0xAF08 (.set [(1 : Foe).x]) (turnC 1) n0 (n1 + 1) r) := by
  obtain ⟨g, e | ⟨e, q⟩ | ⟨e, d0⟩⟩ := g
  · refine (turn_out (k := 1) (by decide) h1 g.here g.tl g.herd.one g.herd.zero e).mono fun c' T => ⟨Goes.turned1 g T, .inl ?_⟩
    rcases T.fate with f | f | ⟨_, s, _⟩
    · exact f
    · exact e.of (.inl (f _ (by decide)))
    · exact e.of (.inl (s.1 _ (by decide)))
  · have e9 := e 0x791 (by decide)
    refine (turn_ctrl (k := 1) (by decide) h1 g.here g.tl g.herd.one g.herd.zero ((e _ (by decide)).trans z)
      (q.imp e9.trans .inr)).mono fun c' T => ⟨Goes.turned1 g T, ?_⟩
    rcases T.fate with f | f | ⟨nd, ⟨s1, s2, s3, s4⟩, _⟩
    · exact .inl f
    · exact .inr (.inl fun a ha => (f a ha).trans (e a ha))
    · have q : r0 0x791 = 0 := q.resolve_right nd
      rw [e9, q, e _ (by decide)] at s4
      exact .inr (.inr (.inl ⟨fun a ha => (s1 a ha).trans (e a (mem_of (by native_decide) ha)), s2, by rw [s3, e9, q]; rfl, q,
        (s4.resolve_right fun s => absurd s.1 (by decide)).2⟩))
  · refine (turn_ctrl (k := 1) (by decide) h1 g.here g.tl g.herd.one g.herd.zero ((e.rest _ (by decide)).trans z)
      (.inr (.inl ⟨e.count, e.up⟩))).mono fun c' T => ⟨Goes.turned1 g T, ?_⟩
    rcases T.fate with f | f | ⟨_, ⟨s1, s2, s3, _⟩, d, d'⟩
    · exact .inl f
    · exact .inr (.inr (.inl (e.same f)))
    · exact .inr (.inr (.inr ⟨⟨fun a ha => (s1 a ha).trans (e.rest a ha), s2, by rw [s3, e.count]; rfl, e.none, e.down⟩, d' d0, d⟩))

/-! ## The ways between the turns, and the slots 2 to 5 -/

theorem next_go {S : Ram → Prop} (st : ∀ {x y : Ram}, S x → (∀ a ∈ his ++ foes, y a = x a) → S y) {k : Foe} (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) {n0 n1 : Nat}
    {c : Plan.Core} {r : Ram} (g : With S 0xAF08 (.set [k.x]) (turnC k) n0 n1 r c) : Thru late.spec V c (With S 0xAF05 (.set [(k + 1).x]) (turnC (k + 1)) n0 n1 r) := by
  refine (way (l := [] ++ turnC k) (l' := [] ++ turnC (k + 1)) (List.all_eq_true.1 own_next k hk) g.here g.tl).mono ?_
  rintro c' ⟨h', t', kept, s⟩
  exact ⟨⟨h', Has.unsort (l := turnC (k + 1)) t' (List.all_eq_true.1 turns_plain (k + 1) ((by decide : ∀ k : Foe, k + 1 ∈ ([0, 1, 2, 3, 4, 5] : List Foe)) k)),
    g.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g.same a ha)⟩, st g.him fun a ha => kept a (mem_of (by native_decide) ha)⟩

theorem still_go {S : Ram → Prop} (st : ∀ {x y : Ram}, S x → (∀ a ∈ his ++ foes, y a = x a) → S y) {k : Foe} (hk : k ∈ ([2, 3, 4] : List Foe)) {n0 n1 : Nat}
    {c : Plan.Core} {r : Ram} (g : With S 0xAF05 (.set [k.x]) (turnC k) n0 n1 r c) : Thru late.spec V c (With S 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
  have go {q : Cells} (hq : q ∈ [offC k, flagC k]) (w : Has q c.p.ram) (f : ∀ r', Has q r' → Has (offC k) r' ∨ Has (flagC k) r') :
      Thru late.spec V c (With S 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
    refine (still_by ((by decide : ∀ k ∈ ([2, 3, 4] : List Foe), k ∈ ([0, 1, 2, 3, 4] : List Foe)) k hk) hq g.here g.tl w).mono ?_
    rintro c' ⟨h', t', w', same⟩
    have sub {l : Foe → List UInt16} (hl : (([2, 3, 4] : List Foe).all fun k => (l k).all fun a =>
        (his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)).contains a) = true) :
        ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := fun k =>
          his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) hl hk ha)
    have five := sub (l := fun _ => lookOf 5) (by native_decide)
    refine ⟨⟨h', t', ⟨g.herd.zero.same (sub (l := fun _ => wholeOf 0) (by native_decide)), g.herd.one.same (sub (l := fun _ => wholeOf 1) (by native_decide)),
      fun j hj => ?_, ?_⟩, fun a ha => (sub (l := fun _ => saved) (by native_decide) a ha).trans (g.same a ha)⟩, st g.him (sub (l := fun _ => his ++ foes) (by native_decide))⟩
    · by_cases e : j = k
      · subst e; exact f _ w'
      · have m : ∀ a ∈ lookOf j, a ∈ looksBut k := by
          have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => ([2, 3, 4] : List Foe).all fun j =>
            j == k || (lookOf j).all fun a => (looksBut k).contains a) = true) k hk) j hj
          simpa [e] using this
        have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (List.mem_append_right _ (List.mem_append_right _ (m a ha)))
        exact (g.herd.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
          (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · exact g.herd.six.imp (fun h => h.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide))
        (fun h => h.same fun d hd => five _ (by rw [List.mem_singleton.1 hd]; decide))
  rcases g.herd.rest k hk with w | w
  · exact go List.mem_cons_self w fun _ => .inl
  · exact go (List.mem_cons_of_mem _ List.mem_cons_self) w fun _ => .inr

/-- What the sixth turn keeps, besides his cells. -/
theorem six_goes {n0 n1 : Nat} {c c' : Plan.Core} {r : Ram} (g : Goes 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) (h' : Here 0xAF08 0xF9 (.set [(5 : Foe).x]) c')
    (t' : Has (turnC 5) c'.p.ram) (w : Has (offC 5) c'.p.ram ∨ Has itemK c'.p.ram) (same : ∀ a ∈ sixKept, c'.p.ram a = c.p.ram a) :
    Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c' := by
  have m {l : List UInt16} (hl : (l.all fun a => sixKept.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_of hl ha)
  refine ⟨h', t', ⟨g.herd.zero.same (m (by native_decide)), g.herd.one.same (m (by native_decide)), fun j hj => ?_, w⟩,
    fun a ha => (m (l := saved) (by native_decide) a ha).trans (g.same a ha)⟩
  have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (ks := [2, 3, 4]) (l := lookOf) (m := fun _ => sixKept) (by native_decide) hj ha)
  exact (g.herd.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
    (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))

theorem six_go {n0 n1 : Nat} {c : Plan.Core} {r r0 : Ram} (z : r0 0x0E = 8) (g : With (After r0) 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (With (After r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
  have go {pre : Cells} {posts : List Cells} (hp : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 sixKept pre posts = true)
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (With (After r0) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨six_goes g.toGoes h' post.right (q l' hl' _ post.left) fun a ha => same a (List.mem_append_right _ ha), g.him.same fun a ha => same a (mem_of (by native_decide) ha)⟩
  have ok (q : Cells) (hq : q ∈ [offC 5, itemC 0x30, itemC 0x31]) := List.all_eq_true.1 own_six q hq
  by_cases w : Has (offC 5) c.p.ram
  · exact go (ok _ List.mem_cons_self) w (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .inl, fun _ => .inl⟩)
  · have on := six_on g.here.mem w
    have k : (VS.set [0x2E, 0x30, 0x31]).mem (c.p.ram 0x1B) = true := (g.herd.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have it (v : UInt8) (e : c.p.ram 0x1B = v) : Has (itemC v) c.p.ram := fun d hd => by
      simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem, e]
    have q (v : UInt8) (hv : v ∈ ([0x2E, 0x30, 0x31] : List UInt8)) : ∀ l ∈ [offC 5, itemC v], ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r' := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ h => .inr (item_of hv h)⟩
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · rcases g.him.either with o | ⟨e, _⟩
      · exact go out_six (o.has.app (it 0x2E k)) (q 0x2E (by decide))
      · exact (power_by g.here g.tl (it 0x2E k) (e.trans z)).mono fun c' P => ⟨six_goes g.toGoes P.here P.tl P.slot P.kept, P.fate.elim .inl fun e =>
          g.him.same fun a ha => (List.mem_append.1 ha).elim (e a) fun ha => P.kept a (mem_of (l := foes) (by native_decide) ha)⟩
    · exact go (ok _ (by simp)) (it 0x30 k) (q 0x30 (by decide))
    · exact go (ok _ (by simp)) (it 0x31 k) (q 0x31 (by decide))

/-- **The fireballs and the six turns, whatever they do to him.** -/
theorem slots_hit {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram)
    (z : c.p.ram 0x0E = 8) (q : c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ Downed 0 c.p.ram ∧ Downed 1 c.p.ram)) :
    Thru late.spec V c (With (After c.p.ram) 0xAF08 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram) := by
  refine (fire_by h b H q).bind fun c1 g1 => ?_
  refine Thru.bind (Q := With (Front c.p.ram) 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) own_first g1.here g1.tl).mono ?_
    rintro c' ⟨h', t', kept, s⟩
    have k {l : List UInt16} (hl : (l.all fun a => ownAll.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c1.p.ram a := fun a ha => kept a (mem_of hl ha)
    exact ⟨⟨h', Has.unsort (l := turnC 0) t' mid_plain, g1.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g1.same a ha)⟩,
      fun a ha => (kept a (List.mem_append_left _ ha)).trans (g1.him.1 a ha), g1.him.2.imp_right fun ⟨v, d0, d1⟩ =>
        ⟨v, Downed.same d0 (k (by native_decide)), Downed.same d1 (k (by native_decide))⟩⟩
  refine (slot0 h0 z g2).bind fun c3 g3 => ?_
  refine (next_go Between.same (k := 0) (by decide) g3).bind fun c4 g4 => ?_
  refine (slot1 h1 z g4).bind fun c5 g5 => ?_
  refine (next_go After.same (k := 1) (by decide) g5).bind fun c6 g6 => ?_
  refine (still_go After.same (k := 2) (by decide) g6).bind fun c7 g7 => ?_
  refine (next_go After.same (k := 2) (by decide) g7).bind fun c8 g8 => ?_
  refine (still_go After.same (k := 3) (by decide) g8).bind fun c9 g9 => ?_
  refine (next_go After.same (k := 3) (by decide) g9).bind fun c10 g10 => ?_
  refine (still_go After.same (k := 4) (by decide) g10).bind fun c11 g11 => ?_
  exact (next_go After.same (k := 4) (by decide) g11).bind fun c12 g12 => six_go z g12

#print axioms slots_hit
end Smb.Level.Surface.Hits

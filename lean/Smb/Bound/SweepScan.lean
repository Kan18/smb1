import Smb.Bound.SweepStep
import Smb.Exec.Game.SweepScan

/-!
# Soundness of streaming exploration

The ghost set P contains already processed states. It is never materialized
at runtime. A cache entry is reusable only when *all* states represented by
it have already been processed. Thus an unbounded busy-wait (for example a
PPU-dependent loop) requires no termination hypothesis. A finite fuel limit
bounds the certificate computation, never the modeled execution.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan

theorem Fits.mono {a b : Node} {p : Plain} (h : Fits a p) (sub : a.sub b = true) :
    Fits b p := by
  simp only [Node.sub,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at sub
  obtain ⟨⟨⟨⟨⟨⟨pc,sp⟩,ar⟩,xr⟩,yr⟩,pr⟩,mem⟩ := sub
  refine ⟨h.pc.trans pc,h.sp.trans sp,VS.sub_sound ar h.a,VS.sub_sound xr h.x,
    VS.sub_sound yr h.y,VS.sub_sound pr h.p,h.i,h.bad,by simp [Node.view],?_,by simp⟩
  intro i
  by_cases hi : i.toNat < b.g.size
  · have m := mem i.toNat hi
    rw [show i.toNat.toUInt16 = i from UInt16.ofNat_toNat] at m
    exact VS.sub_sound m (h.glob i)
  · simp [gAt,Array.getD,hi,VS.mem]

theorem Fits.accepts {s : Node} {b : Box} {p : Plain} (h : Fits s p)
    (ok : acceptsBox s b = true) (prot : UInt16 → Bool) : Holds prot #[] p.ram b p := by
  simp only [acceptsBox,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨pc,sp⟩,ar⟩,xr⟩,yr⟩,pr⟩,mem⟩ := ok
  exact ⟨h.pc.trans pc,h.sp.trans sp,VS.sub_sound ar h.a,VS.sub_sound xr h.x,
    VS.sub_sound yr h.y,VS.sub_sound pr h.p,h.i,h.bad,
    fun c hc => VS.sub_sound (mem c hc) (h.glob _),fun _ => rfl,fun _ _ => rfl⟩

theorem tickets_sound {δ : Type} [Device δ] {s : Node} {rom : Cart} {t : Plan.Mach δ}
    {next : List Node} {rows : List (Ticket rom)} (hc : Code rom t.p) (h : Fits s t.p)
    (ok : useTickets rom s rows = some next) :
    (Code rom (CPU.step.run t).2.p ∧ ∃ u ∈ next, Fits u (CPU.step.run t).2.p) ∧
    ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  induction rows with
  | nil => exact advance_sound hc h ok
  | cons r l ih =>
    rw [useTickets] at ok
    split at ok
    · rename_i fits
      cases ok
      have chk : Smb.Mach.boxM rom (protect r.patch.wr) #[] (spread r.patch.bs) r.before = true := r.checked
      obtain ⟨⟨cart,b,hb,post⟩,ctrl⟩ := row_step chk hc (h.accepts fits _)
      rw [lookup_spread] at hb
      exact ⟨⟨cart,_,List.mem_map_of_mem hb,h.target post⟩,ctrl⟩
    · exact ih ok

abbrev States := Bool → Plain → Prop

def Mark.has (m : Mark) (e : Bool) (p : Plain) := m.seen = e ∧ Fits m.node p

def Any (ms : List Mark) (e : Bool) (p : Plain) : Prop := ∃ m ∈ ms, Mark.has m e p

theorem Mark.has.mono {a b : Mark} {e : Bool} {p : Plain} (h : a.has e p)
    (sb : a.sub b = true) : b.has e p := by
  obtain ⟨same,s⟩ := Bool.and_eq_true_iff.mp sb
  exact ⟨(beq_iff_eq.mp same).symm.trans h.1,h.2.mono s⟩

theorem expand_sound {a : Mark} {e : Bool} {p : Plain} (cfg : Scan) (h : a.has e p) :
    (cfg.expand a).has e p := by
  unfold Scan.expand
  split
  · dsimp only
    split
    · rename_i hs
      exact ⟨h.1,h.2.mono hs⟩
    · exact h
  · exact h

/-- All properties of a step that cross the checker boundary, including a
*concrete* witness whenever the accounting bit becomes true. -/
structure Move (cfg : Scan) (I : States) (e : Bool) (p : Plain) : Prop where
  here : ∃ n, Fits n p ∧ cfg.stop n = false ∧ cfg.good n = true
  next : ∀ {δ : Type} [Device δ] (t : Plan.Mach δ), t.p = p → Code cfg.rom p →
    let u := (CPU.step.run t).2
    Code cfg.rom u.p ∧ (u.ctrl = t.ctrl ∨ u.ctrl &&& 0x80 = 0) ∧
      ∃ d, I d u.p ∧ (d = true → e = true ∨ (p.regs.pc = 0x90CC ∧ p.regs.y = 0x4B))

theorem Move.mono {cfg : Scan} {I J : States} {e p} (h : Move cfg I e p)
    (sub : ∀ d u, I d u → J d u) : Move cfg J e p := by
  refine ⟨h.here,?_⟩
  intro δ _ t hp code
  obtain ⟨c,k,d,z,v⟩ := h.next t hp code
  exact ⟨c,k,d,sub _ _ z,v⟩

def live (P : States) (w : Work) : States :=
  fun e p => P e p ∨ Any w.todo e p ∨ Any w.ends e p

structure Progress (cfg : Scan) (start : Node) (w : Work) (P : States) : Prop where
  fromStart : ∀ p, Fits start p → live P w false p
  remembered : ∀ e p, Any w.book e p → P e p
  finished : ∀ m ∈ w.ends, cfg.stop m.node = true
  processed : ∀ e p, P e p → Move cfg (live P w) e p

def Ready (cfg : Scan) (start : Node) (w : Work) := ∃ P, Progress cfg start w P

theorem ready_init (cfg : Scan) (s : Node) : Ready cfg s {todo := [⟨false,s⟩]} := by
  refine ⟨fun _ _ => False, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => Or.inr (Or.inl ⟨_,.head _,rfl,h⟩)
  · simp [Any]
  · simp
  · simp

theorem progress_tick {cfg : Scan} {start : Node} {w w' : Work}
    (r : Ready cfg start w) (step : w.tick cfg = some w') : Ready cfg start w' := by
  obtain ⟨todo,book,ends⟩ := w
  cases todo with
  | nil => simp [Work.tick] at step
  | cons a l =>
    obtain ⟨P,h⟩ := r
    let s := cfg.expand a
    let rest : Work := ⟨l,book,ends⟩
    have cover {J : States} (prev : ∀ e p, live P rest e p → J e p)
        (head : ∀ e p, s.has e p → J e p) :
        ∀ e p, live P ⟨a::l,book,ends⟩ e p → J e p := by
      rintro e p (old | ⟨b,hb,z⟩ | end_)
      · exact prev e p (.inl old)
      · rcases List.mem_cons.mp hb with he | ht
        · subst b; exact head _ _ (expand_sound cfg z)
        · exact prev e p (.inr (.inl ⟨_,ht,z⟩))
      · exact prev e p (.inr (.inr end_))
    by_cases cached : book.any (s.sub ·) = true
    · have eq : w' = rest := by simpa [Work.tick,rest,s,cached] using step.symm
      subst w'
      obtain ⟨b,hb,sb⟩ := List.any_eq_true.mp cached
      have sub := cover (J := live P rest) (fun _ _ h => h)
        (fun _ _ z => .inl (h.remembered _ _ ⟨b,hb,z.mono sb⟩))
      exact ⟨P,fun _ z => sub _ _ (h.fromStart _ z),h.remembered,h.finished,
        fun _ _ z => (h.processed _ _ z).mono sub⟩
    have miss := Bool.eq_false_iff.mpr cached
    by_cases stop : cfg.stop s.node = true
    · let out : Work := ⟨l,book,s::ends⟩
      have eq : w' = out := by
        simp only [Work.tick,show cfg.expand a = s from rfl,miss,stop,Bool.false_eq_true,↓reduceIte] at step
        exact Option.some.inj step.symm
      subst w'
      have sub : ∀ e p, live P ⟨a::l,book,ends⟩ e p → live P out e p := by
        apply cover
        · rintro e p (old | wait | ⟨b,hb,z⟩)
          · exact .inl old
          · exact .inr (.inl wait)
          · exact .inr (.inr ⟨b,.tail _ hb,z⟩)
        · exact fun _ _ z => .inr (.inr ⟨s,.head _,z⟩)
      refine ⟨P,fun _ z => sub _ _ (h.fromStart _ z),h.remembered,?_,
        fun _ _ z => (h.processed _ _ z).mono sub⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | ht
      · exact stop
      · exact h.finished b ht
    have no := Bool.eq_false_iff.mpr stop
    have fan : cfg.good s.node = true ∧ ∃ ns, cfg.next s.node = some ns ∧
        rest.push cfg s ns = w' := by
      simp only [Work.tick,show cfg.expand a = s from rfl,miss,no,Bool.false_eq_true,↓reduceIte] at step
      cases hg : cfg.good s.node with
      | false => simp [hg] at step
      | true =>
        cases ha : cfg.next s.node with
        | none => simp [hg,ha] at step
        | some ns => exact ⟨rfl,ns,rfl,by simpa [hg,ha,rest] using step⟩
    obtain ⟨good,ns,ok,rfl⟩ := fan
    let Q : States := fun e p => P e p ∨ s.has e p
    let out := rest.push cfg s ns
    have sub : ∀ e p, live P ⟨a::l,book,ends⟩ e p → live Q out e p := by
      apply cover
      · rintro e p (old | ⟨b,hb,z⟩ | end_)
        · exact .inl (.inl old)
        · exact .inr (.inl ⟨b,List.mem_append_right _ hb,z⟩)
        · exact .inr (.inr end_)
      · exact fun _ _ z => .inl (.inr z)
    refine ⟨Q,fun _ z => sub _ _ (h.fromStart _ z),?_,h.finished,?_⟩
    · rintro e p ⟨b,hb,z⟩
      simp only [Work.push,rest] at hb
      split at hb
      · rcases List.mem_cons.mp hb with hEq | ht
        · exact .inr (hEq ▸ z)
        · exact .inl (h.remembered _ _ ⟨_,ht,z⟩)
      · exact .inl (h.remembered _ _ ⟨_,hb,z⟩)
    · rintro e p (old | hs)
      · exact (h.processed _ _ old).mono sub
      refine ⟨⟨s.node,hs.2,no,good⟩,?_⟩
      intro δ _ t hp code
      subst p
      obtain ⟨⟨cart,u,hu,fit⟩,ctrl⟩ := tickets_sound code hs.2 ok
      refine ⟨cart,ctrl,s.now,.inr (.inl ⟨⟨s.now,u⟩,List.mem_append_left _ (List.mem_map.mpr ⟨_,hu,rfl⟩),
        rfl,fit⟩),?_⟩
      simp only [Mark.now,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
      rintro (seen | ⟨pc,y⟩)
      · exact .inl (hs.1.symm.trans seen)
      · exact .inr ⟨hs.2.pc.trans pc,by simpa [VS.mem] using VS.sub_sound y hs.2.y⟩

theorem ready_widen {cfg : Scan} {start : Node} {w : Work} {l : List Mark}
    (r : Ready cfg start w) (h : (w.todo.all fun x => l.any (x.sub ·)) = true) :
    Ready cfg start { w with todo := l } := by
  obtain ⟨P,hp⟩ := r
  have sub : ∀ e p, live P w e p → live P {w with todo := l} e p := by
    rintro e p (z | ⟨a,ha,z⟩ | z)
    · exact .inl z
    · obtain ⟨b,hb,ab⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
      exact .inr (.inl ⟨b,hb,z.mono ab⟩)
    · exact .inr (.inr z)
  exact ⟨P,fun _ z => sub _ _ (hp.fromStart _ z),hp.remembered,hp.finished,
    fun _ _ z => (hp.processed _ _ z).mono sub⟩

theorem ready_schedule {cfg : Scan} {start : Node} {w : Work} (r : Ready cfg start w) :
    Ready cfg start (w.schedule cfg) := by
  unfold Work.schedule
  split
  · split
    · exact r
    · dsimp only
      split
      · rename_i cover; exact ready_widen r cover
      · exact r
  · exact r

theorem ready_scan {cfg : Scan} {start : Node} {w : Work} (r : Ready cfg start w) (n : Nat) :
    Ready cfg start (w.scan cfg n) := by
  induction n generalizing w with
  | zero => exact r
  | succ n ih =>
    rw [Work.scan]
    cases h : (w.schedule cfg).tick cfg with
    | none => exact r
    | some u => exact ih (progress_tick (ready_schedule r) h)

theorem passes_sound {cfg : Scan} {start : Node} {n : Nat} {post : Mark → Bool}
    (h : passes cfg n start post = true) :
    ∃ I : States, (∀ p, Fits start p → I false p) ∧
      ∀ e p, I e p → Move cfg I e p ∨
        ∃ m ∈ (run cfg n start).ends, m.has e p ∧ cfg.stop m.node = true ∧ post m = true := by
  obtain ⟨P,inv⟩ := ready_scan (ready_init cfg start) n
  simp only [passes,run,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at h
  refine ⟨_,inv.fromStart,?_⟩
  rintro e p (seen | ⟨m,hm,z⟩ | ⟨m,hm,z⟩)
  · exact .inl (inv.processed e p seen)
  · rw [h.1] at hm; contradiction
  · exact .inr ⟨m,hm,z,inv.finished _ hm,h.2 _ hm⟩

#print axioms passes_sound
end Smb.Bound.Sweep

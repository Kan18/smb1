import Smb.Level.Room.CalmClock

/-!
# The timers' loop for `calm`, with the two timers of his movement

`downJoint` is `timersJoint` for the same cut `$8100` to `$8119`, and says of `$783` and `$784` that they go down by one unless they are 0.
Three tables run over the same instructions, one for each timer; `Thru.both` puts what they say together.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach

/-- Two facts about the first visit to `b`. -/
theorem Thru.both {S : Spec} {V : List UInt16} {c : Plan.Core} {Q R : Plan.Core → Prop} {b : UInt16} (h : Thru S V c Q) (h' : Thru S V c R)
    (hb : b ∈ V) (hq : ∀ c', Q c' → c'.p.regs.pc = b) (hr : ∀ c', R c' → c'.p.regs.pc = b) : Thru S V c fun c' => Q c' ∧ R c' := by
  intro δ _ t e k hk
  rcases h δ t e k hk with n | ⟨m, hm, s, q⟩
  · exact .inl n
  rcases h' δ t e k hk with n | ⟨m', hm', s', r⟩
  · exact .inl n
  refine .inr ⟨m, hm, s, q, ?_⟩
  have e : m' = m := by
    rcases Nat.lt_trichotomy m' m with lt | eq | lt
    · exact absurd (hr _ r) fun e => (s.before m' lt).2.2 (by have h := hb; rw [← e] at h; exact h)
    · exact eq
    · exact absurd (hq _ q) fun e => (s'.before m lt).2.2 (by have h := hb; rw [← e] at h; exact h)
  exact e ▸ r

namespace Play
open Smb.Sum Smb.Goal

/-- `Area.cases`, with the end not visited before. -/
theorem Area.casesAt {A : Area} {hints : String} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {cases : List (Cells × Cells)}
    (hp : A.casesOk hints pc end_ s w cases = true) {q : Cells × Cells} (hq : q ∈ cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hpre : ∀ d ∈ q.1, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec (end_ :: V) c fun c' => A.Across end_ s w c.p.ram c' ∧ ∀ d ∈ q.2, d.2.mem (c'.p.ram d.1) = true := by
  simp only [Area.casesOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 hp q hq
  simp only [Area.caseOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with cells := q.1 } c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, hr⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex x hx
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      fun d hd => VS.sub_sound (h4 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hx; exact absurd hx List.not_mem_nil
end Play
end Smb.Level

namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- A timer after the loop. -/
def lower (u : UInt8) : UInt8 := if u != 0 then u - 1 else 0
def lowerCases (a : UInt16) : List (Cells × Cells) := allBytes.map fun u => ([(a, .set [u])], [(a, .set [lower u])])

theorem calm_783 : calm.casesOk (frameHints ++ "track 783\n") 0x8100 0x8119 0xFC clockRanges (lowerCases 0x783) = true := by native_decide
theorem calm_784 : calm.casesOk (frameHints ++ "track 784\n") 0x8100 0x8119 0xFC clockRanges (lowerCases 0x784) = true := by native_decide

/-- What the loop does. -/
structure Down (r r' : Ram) : Prop extends Lowered r r' where
  t783 : r' 0x783 = lower (r 0x783)
  t784 : r' 0x784 = lower (r 0x784)

def downJoint : Joint calm where
  cut := timersCut
  eff := Down
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have at_ : At 0x8100 0xFC c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have ta := Area.casesAt calm_timers (List.mem_map.2 ⟨c.p.ram 0x787, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have tb := Area.casesAt calm_783 (List.mem_map.2 ⟨c.p.ram 0x783, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have tc := Area.casesAt calm_784 (List.mem_map.2 ⟨c.p.ram 0x784, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have all := (ta.both tb List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).both tc List.mem_cons_self
      (fun _ h => h.1.1.here.pc) fun _ h => h.1.here.pc
    refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨⟨q, p1⟩, _, p2⟩, _, p3⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨⟨?_, q.same⟩, ?_, ?_⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    · have := p1 _ (List.mem_singleton.2 rfl)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, lowered] at this
      split at this
      · rename_i e; exact .inl (by rw [e]; simpa using this)
      · rename_i e; exact (by simpa using this : _ ∨ _).imp id fun h => ⟨e, h⟩
    · simpa [VS.mem] using p2 _ (List.mem_singleton.2 rfl)
    · simpa [VS.mem] using p3 _ (List.mem_singleton.2 rfl)

#print axioms downJoint
end Smb.Level.Room

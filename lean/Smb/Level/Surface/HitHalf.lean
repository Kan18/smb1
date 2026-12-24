import Smb.Level.Surface.HitEnd

/-!
# The second half of a frame with any contact

From `Midway` at `$AEF6` to the handler's end at `$8178`, nothing said of where he or the enemies are, of the game timer or of the misc objects: he is `Sound`
again, or something has interrupted him (`$0E` is 9, A, B or C).
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

theorem sound_of {r0 r : Ram} (M : Smb.Level.Surface.Falling.Midway r0) (h : After r0 r) : Smb.Level.Surface.Falling.Sound r ∨ Out r := by
  have st {v : UInt8} (s : Stomped v r0 r) (q : r 0x791 = 0 ∨ r 0x791 = 1 ∨ (r 0x791 = 2 ∧ Downed 0 r ∧ Downed 1 r)) : Smb.Level.Surface.Falling.Sound r := by
    refine ⟨⟨M.aloft.toAiry.stomps (.inl s.down) s.up fun i hi => s.rest i (mem_of (by native_decide) hi), ?_⟩,
      ⟨(s.rest _ (by decide)).trans M.play.mode, (s.rest _ (by decide)).trans M.play.freeze, (s.rest _ (by decide)).trans M.play.size⟩, q⟩
    rw [s.rest 0x1D (by decide)]; exact M.aloft.state
  rcases h with h | h | h | ⟨h, d⟩
  · exact .inr h
  · refine .inl ⟨M.aloft.kept (fun i hi => h i (mem_of (by native_decide) hi)) (.inl (h _ (by decide))),
      ⟨(h _ (by decide)).trans M.play.mode, (h _ (by decide)).trans M.play.freeze, (h _ (by decide)).trans M.play.size⟩, ?_⟩
    rw [h 0x791 (by decide)]
    exact M.armed.imp_right fun a => .inl a.1
  · exact .inl (st h (.inr (.inl h.count)))
  · exact .inl (st h (.inr (.inr ⟨h.count, d⟩)))

/-- **The second half of a frame, any contact.** -/
theorem half_any {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (M : Smb.Level.Surface.Falling.Midway c.p.ram) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd (n0 + 1) (n1 + 1) r' ∧ (Smb.Level.Surface.Falling.Sound r' ∨ Out r')) c.p.ram) :=
  (slots_hit h0 h1 h b H M.play.mode M.armed).bind fun _ g => (tail_hit M.play.mode M.play.size g).mono fun _ R =>
    ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, sound_of M R.rel.2⟩

/-- As asked for: `Sound`, or `$0E` is not 8. -/
theorem half_sound {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (M : Smb.Level.Surface.Falling.Midway c.p.ram) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd (n0 + 1) (n1 + 1) r' ∧ (Smb.Level.Surface.Falling.Sound r' ∨ r' 0x0E ≠ 8)) c.p.ram) :=
  (half_any h0 h1 h b H M).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, R.rel.2.imp_right Out.ne⟩

#print axioms half_any
#print axioms half_sound
end Smb.Level.Surface.Hits

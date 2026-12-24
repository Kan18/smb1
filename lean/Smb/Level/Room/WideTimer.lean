import Smb.Level.Room.WideFrame

/-!
# Play in the bonus room leaves `$747` at 0

`wide_free`: also in the frame in which he goes into the side pipe. The way into the pipe follows the timers only with `$747 = 0` (`side_phased_as`).
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride

theorem free_of {r r' : Ram} (h : Roams r) (hv : Halves lastWide wideWait (effs2 wideHead) tailed (effs2 wideTail) r r') : r' 0x747 = 0 := by
  rcases hv with t | ⟨s, kn, t, t'⟩
  · obtain ⟨a, b, s1, k, t⟩ := Trip.must t
    have k : b = a := k
    subst k
    rcases Trip.gate t with s2 | ⟨x, y, _, _, t⟩
    · exact ((s1.trans s2).1 _ (by decide)).trans h.timer
    · exact absurd t fun t => Trip.not_whole t (by decide)
  · obtain ⟨a0, a1, s1, k, t⟩ := Trip.must t
    have k : a1 = a0 := k
    subst k
    obtain ⟨x, y, s2, l, t⟩ := Trip.goes t
    obtain ⟨a, b, s3, st, t⟩ := Trip.each t
    have st : Stepped a b := st
    have w := waited_of (s1.trans s2) l s3
    obtain ⟨y1, z, g1, g2, g3⟩ := wide_after t
    have q := after_of t'
    have e : z 0x747 = y1 0x747 := by
      rcases g2 with rfl | p
      · rfl
      · exact p.1 _ (by decide)
    exact (q.same 0x747 (by decide)).trans ((g3.1 _ (by decide)).trans (e.trans ((g1.1 _ (by decide)).trans ((st.same _ (by decide) (by decide)).trans
      ((w.keep (by simp)).trans h.timer)))))

section
attribute [local irreducible] roomWide
theorem wide_free {c : Plan.Core} (e : Entry roomWide.Between c) (h : Roams c.p.ram) (n : nine.mem (c.p.ram 0x7F8) = true) {m : Nat} {c' : Plan.Core}
    (k : Tick oneOne c m c') : c'.p.ram 0x747 = 0 := by
  have t := wide_kinds.route e (h.state n) (wide_head_needs h e.ram.mem) fun s _ _ _ => wide_tail_needs s
  rw [wide_spec] at t
  exact free_of h (t.2 m c' k).2.ram.2
end

#print axioms wide_free
end Smb.Level.Room

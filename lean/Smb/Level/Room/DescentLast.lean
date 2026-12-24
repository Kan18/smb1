import Smb.Level.Room.DescentArea

/-!
# The end of the last frame of the way down

At `$B218` the count is over, and `$772` and `$722` are about to be cleared. From there to `$8178` nothing else changes
(`down`), because the engine returns before the enemies once the mode's task is not 3.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def downText : String := lateText ++ "track 722\n"

/-- The solver's pieces from the box `b` to `$8178`, for any contents of RAM in which both players are in `A`'s level. -/
def Area.downOk (A : Area) (b : Box) : Bool :=
  let lateG := lateG A.world A.level A.ev
  let o := (parseOpts downText).1
  let c := Config.parse (parseOpts downText).2
  let e := { b with cells := b.cells.filter fun d => 0x1E0 ≤ d.1 && d.1 ≤ 0x1FF || d.1 == 0x770 }
  let ps := build (solve { c.cfg Slice.rom lateG c.track with widenAfter := 400 } o [e]) o Slice.rom [e] [0x8178] 0xFB []
  allOk (stepM V lateG) #[] [] o.forks lateG [0x778] ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   p.entries.any (Box.le lateG b) && p.exits.all (fun b => b.pc == 0x8178 && b.s == 0xFB && b.p.sub (.set flags) &&
     (known lateG b 0x772).sub (.set [0]) && (known lateG b 0x722).sub (.set [0])) &&
   p.aborts.isEmpty && ((List.range 0x800).all fun n => n == 0x772 || n == 0x722 || p.prot n.toUInt16) && (p.keeps ++ p.owns).isEmpty)

/-- What the end of the last frame leaves of the RAM `r`. -/
def Closed (r r' : Ram) : Prop := r' 0x772 = 0 ∧ r' 0x722 = 0 ∧ ∀ a, a < 0x800 → a ≠ 0x772 → a ≠ 0x722 → r' a = r a

theorem down {A : Area} {b : Box} (hp : Area.downOk A b = true) {c : Plan.Core} (code : Code Slice.rom c.p) (off : c.ctrl &&& 0x80 = 0)
    (hold : Holds (fun _ => true) (lateG A.world A.level A.ev) c.p.ram b c.p) (ctrl : c.p.ram 0x778 < 0x80) :
    Thru A.spec V c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ Closed c.p.ram c'.p.ram := by
  simp only [Area.downOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hk⟩⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, List.mem_range, List.isEmpty_iff]
    at hent hex hab hsv hk
  obtain ⟨e, he, hle⟩ := hent
  refine (calls_sound (lateEnv A) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c code off ctrl
    (fun n hn => by rw [hk] at hn; exact absurd hn List.not_mem_nil)
    ⟨e, he, { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, _⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hex x hx
    refine ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x772), by simpa [VS.mem] using VS.sub_sound h5 (known_mem hh 0x722), fun a ha n1 n2 => ?_⟩
    have k := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
    refine hh.frame a (k.resolve_left fun h => ?_)
    rcases h with h | h
    · exact n1 (UInt16.toNat_inj.1 h)
    · exact n2 (UInt16.toNat_inj.1 h)
  · rw [hab] at hx; exact absurd hx List.not_mem_nil

end Smb.Level.Room

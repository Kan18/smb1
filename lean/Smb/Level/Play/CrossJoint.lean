import Smb.Level.Play.Across

/-!
# A cut whose stretch leaves another X

Like `stretchJoint` for a single case, but what is known of X behind the cut (`x'`) may differ from what is known in front (`x`). Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def crossCut (g : Global) (x x' : VS) (pc end_ : UInt16) (s root : UInt8) (w : List (UInt16 × UInt16)) (q : Case) : Cut where
  pc := pc
  pre b := b.s == s && b.p.sub (.set flags) && low b && b.x.sub x && q.pre.all fun d => (known g b d.1).sub d.2
  after b := q.posts.map fun n => { pastBox b end_ w n with x := x' }
  root := root

/-- What the cut says: one of the case's ends, and nothing else is written. -/
def Crossed (w : List (UInt16 × UInt16)) (q : Case) (r r' : Ram) : Prop :=
  (∃ l ∈ q.posts, ∀ d ∈ l, d.2.mem (r' d.1) = true) ∧ ∀ a, a < 0x800 → inRanges w a = false → r' a = r a

def crossJoint (A : Area) {hints : String} {x x' : VS} {pc end_ : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {q : Case} (root : UInt8)
    (hp : A.crossOk hints x x' pc end_ s [(w, q)] = true) (hw : saved.all (fun a => !inRanges w a) = true) : Joint A where
  cut := crossCut A.G x x' pc end_ s root w q
  eff := Crossed w q
  need _ := True
  sound := by
    intro b c hpc hpre f _
    have hh := f.hold
    simp only [crossCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpre
    simp only [List.all_eq_true, Bool.not_eq_true'] at hw
    refine (Area.cross hp (List.mem_singleton.2 rfl) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (VS.sub_sound h4 hh.x) (fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)) f.mem).mono ?_
    rintro c' ⟨a, hx, l, hl, post⟩
    have g := past_fit f h1 h3 a (new := l) post
    exact ⟨⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, ⟨g.code, g.ctrl, { g.hold with x := hx }, g.mem⟩⟩, ⟨⟨l, hl, post⟩, a.same⟩,
      fun i hi => a.same i (by revert i; decide) (hw i hi)⟩

#print axioms crossJoint
end Smb.Level.Play

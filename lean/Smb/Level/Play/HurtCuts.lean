import Smb.Level.Play.Checks
import Smb.Level.Play.Drift
import Smb.Level.Play.StandCuts

/-!
# What an injury leaves of him: the cuts, in any area

From the enemies to the end of a frame in normal control, any size. Enemies touch him in even frames only and hurt him only with `$791` = 0; the misc objects reach him in odd frames only. So behind an
injury (`$0E` = `$A`) nothing else has happened to him: no stomp comes before it.

* `injureJ`: the whole of `InjurePlayer`, `$D92C` to `$D955`. With `$79E` = 0 he is killed (`$756` = 0) or hurt.
* `forceJ`: `ForceInjury`, `$D931` to `$D955`, when the game timer runs out, or a second hammer meets him dying (the analysis does not see that `$747` stops it); `$756` is 0 there.
* `stompJ`: `$D9E5`, `inc $791`.

While he blinks (`$79E` ≠ 0) `InjurePlayer` does nothing, and he is not hurt in the whole frame (`calmJs`).

`Area.Hurts` is what an area has to supply, and `Hurts.tailOk` the long check. `HurtRead.lean` reads `Injured` from it.
-/
namespace Smb.Level.Play.Hurt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- Two joints at one address: the first where it fits, else the second. -/
def orJoint {A : Area} (j k : Joint A) (h : j.cut.pc = k.cut.pc) : Joint A where
  cut := { pc := j.cut.pc, pre := fun b => j.cut.pre b || k.cut.pre b, after := fun b => if j.cut.pre b then j.cut.after b else k.cut.after b }
  eff r r' := j.eff r r' ∨ k.eff r r'
  need r := j.need r ∧ k.need r
  sound := fun {x c} hpc hpre f n => by
    by_cases p : j.cut.pre x = true
    · refine (j.sound hpc p f n.1).mono fun c' ⟨a, b, s⟩ => ⟨?_, .inl b, s⟩
      simpa only [p, ite_true] using a
    · refine (k.sound (hpc.trans h) ((Bool.or_eq_true _ _ ▸ hpre).resolve_left p) f n.2).mono fun c' ⟨a, b, s⟩ => ⟨?_, .inr b, s⟩
      simpa only [p, ite_false, Bool.false_eq_true] using a

def evens : VS := bytes (· &&& 1 == 0)
def odds : VS := bytes (· &&& 1 == 1)

/-! ## What the cuts write -/

/-- What the injury sets, and what may be written on the way: the player's colours go to the buffer at `$300`. -/
def hurtNew : Cells := [(0x0E, .set [0xA]), (0x1D, .set [1]), (0x747, .set [0xFF]), (0x756, .set [0]), (0x775, .set [0]), (0x79E, .set [8])]
/-- `t`: the last cell of the stack below the return address. -/
def hurtW (t : UInt16) : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0xFF, 0xFF), (0x1E0, t), (0x300, 0x33F), (0x747, 0x747), (0x756, 0x756), (0x775, 0x775), (0x79E, 0x79E)]
def killNew : Cells := [(0x0E, .set [0xB]), (0x747, .set [0xFF]), (0x756, .set [0])]
def killW : List (UInt16 × UInt16) := [(0x0E, 0x0E), (0x1D, 0x1D), (0x57, 0x57), (0x9F, 0x9F), (0xFC, 0xFC), (0x747, 0x747), (0x775, 0x775)]
def allW (t : UInt16) : List (UInt16 × UInt16) := hurtW t ++ killW
/-- What is known of the frame: hurt by an enemy, and by a misc object. -/
def byFoe : Cells := [(9, evens), (0x0E, .set [8]), (0x791, .set [0])]
def byElse : Cells := [(9, odds), (0x0E, .set [8])]
def killPre : Cells := [(0x756, .set [0]), (0x79E, .set [0])]
/-- In the order of the addresses: `$09` and `$0E` are the first two of `req`, `$791` the third. -/
def hurtPre (req : Cells) : Cells := req.take 2 ++ (0x756, .set [1, 2]) :: (req.drop 2 ++ [(0x79E, .set [0])])
theorem mem_hurtPre {req : Cells} {d : UInt16 × VS} : d ∈ hurtPre req ↔ d ∈ req ∨ d = (0x756, .set [1, 2]) ∨ d = (0x79E, .set [0]) := by
  have e : d ∈ req ↔ d ∈ req.take 2 ∨ d ∈ req.drop 2 := by rw [← List.mem_append, List.take_append_drop]
  rw [e]
  simp only [hurtPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | h | h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
def injureFam (t : UInt16) (req : Cells) : List Family := [⟨killW, [⟨killPre, [killNew]⟩]⟩, ⟨hurtW t, [⟨hurtPre req, [hurtNew]⟩]⟩]
def injureNew : List Cells := [killNew, hurtNew]
theorem foe_fits : familiesFit (injureFam 0x1F5 byFoe) (allW 0x1F5) injureNew = true := by native_decide
theorem else_fits : familiesFit (injureFam 0x1F3 byElse) (allW 0x1F3) injureNew = true := by native_decide
def forceFam : List Family := [⟨killW, [⟨[(0x756, .set [0])], [killNew]⟩]⟩]
theorem force_fits : familiesFit forceFam killW [killNew] = true := by native_decide

/-- The stomp's count. -/
def stompFam : List Family := [⟨[(0x791, 0x791)], ([0, 1] : List UInt8).map fun v => ⟨[(0x791, .set [v]), (9, evens)], [[(0x791, .set [v + 1])]]⟩⟩]
theorem stomp_fits : familiesFit stompFam [(0x791, 0x791)] [[(0x791, .set [1, 2])]] = true := by native_decide

def cutHints : String := headHints ++ "\ntrack 1d\ntrack 775\ntrack 791\ntrack 756\ntrack 79e\ntrack 9\n"

/-! ## What is followed -/

/-- All that such a frame leaves alone behind his routine: `standing` (StandCuts.lean) but for `$756` and the star's timer, his size and `$70B`. -/
def left : List UInt16 := [0x754, 0x70B] ++ Idle.standing.filter fun a => ![0x756, 0x79F].contains a
def tells : List UInt16 := [9, 0x0E, 0x747]
/-- Nothing has touched him. -/
def freeM : Follow := { held := tells ++ left }
/-- Behind `InjurePlayer`, whatever it did. -/
def hurtM : Follow := { held := tells ++ 0x79E :: left }
def powerM : Follow := { held := [0x0E] }
/-- He is dying, and may be struck again. -/
def killM : Follow := { held := [], loose := [(0x0E, .set [0xB])] }
/-- In front of the loader: what is said of `$756`. -/
def sizeA : List Cells := [[(0x0E, .set [0xA, 0xB]), (0x756, .set [0])], [(0x0E, .set [8, 9, 0xB, 0xC])]]
def restM : Follow := { held := 0x756 :: hurtM.held }

/-! ## What an area supplies -/

structure Area.Hurts (A : Area) where
  lim : A.limitsOk = true
  size : (gAt A.G 0x756).sub (.set [0, 1, 2]) = true
  foe : A.familiesOk cutHints .top 0xD92C 0xD955 0xF5 (injureFam 0x1F5 byFoe) = true
  misc : A.familiesOk cutHints .top 0xD92C 0xD955 0xF3 (injureFam 0x1F3 byElse) = true
  force5 : A.familiesOk cutHints .top 0xD931 0xD955 0xF5 forceFam = true
  force3 : A.familiesOk cutHints .top 0xD931 0xD955 0xF3 forceFam = true
  stomp : ∀ j : Foe, A.familiesOk cutHints (.set [j.x]) 0xD9E5 0xD9E8 0xF5 stompFam = true
  power : A.puts (hitCells [9, 0xC]) = true
  need : Ram → Prop
  fits : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true
  loads : A.Loads
  keeps : A.loadKeeps restM.held = true

section
variable {A : Area}

def injureAt (z : (gAt A.G 0x756).sub (.set [0, 1, 2]) = true) {s : UInt8} {t : UInt16} {req : Cells} (h : A.familiesOk cutHints .top 0xD92C 0xD955 s (injureFam t req) = true)
    (hf : familiesFit (injureFam t req) (allW t) injureNew = true) (hw : saved.all (fun a => !inRanges (allW t) a) = true) : Joint A :=
  stretchJoint A h (allW t) (req ++ [(0x79E, .set [0])]) injureNew hf hw (fun _ => True) fun r m _ h => by
    have b : r 0x79E = 0 := by simpa [VS.mem] using h (0x79E, .set [0]) (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have v : r 0x756 = 0 ∨ r 0x756 = 1 ∨ r 0x756 = 2 := by simpa [VS.mem] using VS.sub_sound z (m.glob 0x756)
    by_cases o : r 0x756 = 0
    · exact ⟨_, List.mem_cons_self, _, List.mem_singleton.2 rfl, fun d hd => by
        simp only [killPre, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp [VS.mem, b, o]⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_singleton.2 rfl, fun d hd => by
        rcases mem_hurtPre.1 hd with hd | rfl | rfl
        · exact h d (List.mem_append_left _ hd)
        · simpa [VS.mem] using v.resolve_left o
        · simp [VS.mem, b]⟩
theorem injure_pc (z : (gAt A.G 0x756).sub (.set [0, 1, 2]) = true) {s : UInt8} {t : UInt16} {req : Cells} (h : A.familiesOk cutHints .top 0xD92C 0xD955 s (injureFam t req) = true)
    (hf : familiesFit (injureFam t req) (allW t) injureNew = true) (hw : saved.all (fun a => !inRanges (allW t) a) = true) : (injureAt z h hf hw).cut.pc = 0xD92C := by
  unfold injureAt stretchJoint stretchCut; rfl

variable (k : Area.Hurts A)
def Area.Hurts.injureJ : Joint A := orJoint (injureAt k.size k.foe foe_fits (by decide)) (injureAt k.size k.misc else_fits (by decide)) ((injure_pc _ _ _ _).trans (injure_pc _ _ _ _).symm)
def forceAt {s : UInt8} (h : A.familiesOk cutHints .top 0xD931 0xD955 s forceFam = true) : Joint A :=
  stretchJoint A h killW [(0x756, .set [0])] [killNew] force_fits (by decide) (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
theorem force_pc {s : UInt8} (h : A.familiesOk cutHints .top 0xD931 0xD955 s forceFam = true) : (forceAt h).cut.pc = 0xD931 := by unfold forceAt stretchJoint stretchCut; rfl
def Area.Hurts.forceJ : Joint A := orJoint (forceAt k.force5) (forceAt k.force3) ((force_pc _).trans (force_pc _).symm)
/-- In slot `j`'s turn: X has to be known behind it. -/
def Area.Hurts.stompJ (j : Foe) : Joint A := stretchJoint A (k.stomp j) [(0x791, 0x791)] [(0x791, .set [0, 1]), (9, evens)] [[(0x791, .set [1, 2])]] stomp_fits (by decide) (fun _ => True)
  fun r _ _ h => by
    have e : r 0x791 = 0 ∨ r 0x791 = 1 := by simpa [VS.mem] using h (0x791, .set [0, 1]) (by simp)
    exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨r 0x791, by simpa using e, rfl⟩, fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [VS.mem]
      · rw [List.mem_singleton.1 hd]; exact h (9, evens) (by simp)⟩
/-- A power-up. -/
def Area.Hurts.powerJ : Joint A := hitJoint A k.lim [9, 0xC] k.power
def Area.Hurts.loadJ : Joint A := loadJointIn A k.lim k.need k.fits k.loads restM.held k.keeps

def Area.Hurts.tailJs : List (Station A) :=
  [(.opt, k.injureJ, hurtM), (.opt, k.powerJ, powerM), (.opt, k.forceJ, killM), (.must, factJoint A k.lim 0xAF6D sizeA, restM), (.must, k.loadJ, restM)]
/-- Where `InjurePlayer` does nothing or is not reached. -/
def Area.Hurts.calmJs : List (Station A) := [(.opt, k.powerJ, powerM), (.opt, k.forceJ, killM), (.must, k.loadJ, powerM)]
end

/-- At the enemies in normal control, with `lo` known below the stack and `hi` above it. -/
def tailAt (lo hi : Cells) : Box := tailBox lo 8 [(0x70B, .set [0])] ((0x747, .set [0]) :: hi)
/-- An odd frame, when he does not blink; and the two halves of `$79E` ≠ 0 (a set of 255 values is not followed). -/
def oddAt : Box := tailAt [(9, odds)] [(0x79E, .set [0])]
def blinks (up : Bool) : VS := bytes fun u => if up then 0x80 ≤ u else 1 ≤ u && u < 0x80
def blinkAt (up : Bool) : Box := tailAt [] [(0x79E, blinks up)]
/-- `$0E` and `$747` are kept apart, in the hammer's routines (`$BAC3`, `$D7C4`), the misc objects' (`$BB96`) and the game timer's (`$B74F`) too. -/
def tailH : String := tailHints ++ "\ntrack e\ntrack 747\ntrack 791\ntrack 79e\ntrack 9\nsplitcr e 8000 ffff\npsplit bac3 e 747\npsplit d7c4 e 747\npsplit bb96 e 747\npsplit b74f e 747\n"
end Smb.Level.Play.Hurt

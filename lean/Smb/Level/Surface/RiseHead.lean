import Smb.Level.Surface.SoleLands

/-!
# On his way up near the floor: the boxes

A big Mario breaks whatever tile below the solid ones he hits with his head (`soft`), and goes on with `$9F` = `$FE`: the one thing in the collision that lets him rise with a
speed he did not have. At `$CE` = `$A2` or more his head is in rows 8 to 10. With no such tile there (`RiseCrown`) all that can happen is the ceiling's `$9F` = 1. The castle is made of
soft tiles and drawn while he is on the stairs: its columns 202 to 207 may be left out if his head is not there (`crowns`, like `spots`).
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Neither air nor solid for a head (`$DF8B`): bricks, blocks, coins, the castle. -/
def soft (u : UInt8) : Bool := u != 0 && (u < 0x10 || (0x40 ≤ u && u < 0x61) || (0x80 ≤ u && u < 0x88) || (0xC0 ≤ u && u < 0xC4))
def headRows : List UInt16 := rowOf 8 ++ rowOf 9 ++ rowOf 10
/-- Without columns 10 to 15 of the first half. -/
def headRows78 : List UInt16 := headRows.filter fun a => !(a < 0x5D0 && 10 ≤ a &&& 15)
def crowns : Array Spot := #[⟨headRows, []⟩, ⟨headRows78, [(0x6D, areaV (· &&& 1 == 1) 0x6D), (0x86, areaV (· < 0x80) 0x86)]⟩,
  ⟨headRows78, [(0x6D, areaV (· &&& 1 == 1) 0x6D), (0x86, areaV (fun u => 0x80 ≤ u && u < 0xF8) 0x86)]⟩,
  ⟨headRows78, [(0x6D, areaV (· &&& 1 == 1) 0x6D), (0x86, areaV (0xF8 ≤ ·) 0x86)]⟩,
  ⟨headRows78, [(0x6D, evenV), (0x86, areaV (· < 0x80) 0x86)]⟩, ⟨headRows78, [(0x6D, evenV), (0x86, areaV (fun u => 0x80 ≤ u && u < 0x98) 0x86)]⟩]
def crown (k : Fin 6) : Spot := crowns[k.val]
def Spot.firm (q : Spot) : Cells := q.floor.map (fun a => (a, areaV (fun u => !soft u) a)) ++ q.place

/-- Between `$A2` and the floor. -/
def lowV : VS := bytes fun u => 0xA2 ≤ u && u < 0xB5
def headC (k : Fin 6) : Cells := (crown k).firm ++ (0x0E, .set [8]) :: (0xB5, .set [1]) :: stateC ++ (0xCE, lowV) :: (0x9F, bytes (0x80 ≤ ·)) :: homeC ++ bodyC
def throughC : Cells := (0x0E, .set [8]) :: (0xB5, .set [1]) :: stateC ++ (0xCE, lowV) :: adderC ++ homeC ++ bodyC ++ retC
/-- Air is kept apart from the solid tiles. -/
def headHs : String := headHints ++ tracks ([0xEB, 0xCE, 0x9F, 6, 2, 0x6D, 0x86] ++ headRows) ++ probes ["e3e9"] ++
  "psplita df8f\nsplitab e41d e41e 1\nsplitcb 3 e41f e431 1\nsplitab e431 e431 1\nsplitab dcc4 dcd8 1\n"

/-! ## Behind his head -/

/-- Where his feet and sides are: no coin there, which would end the collision. -/
def restRows : List UInt16 := headRows ++ rowOf 11
def restHs : String := headHints ++ tracks ([0xEB, 0xCE, 0x9F, 2, 6] ++ restRows) ++ probes ["e3e8", "e3ec"]
/-- A landing from there: his height stays known, so his sides look at the map and not beyond it. -/
def lowFam : List Family := [⟨landW, ((List.range 256).filter fun n => 0xA2 ≤ n && n < 0xB5).map fun n =>
  ⟨[(0x0E, .set [8]), (0xCE, .set [n.toUInt8])], [3, 8].map fun g => [(0x0E, .set [g]), (0x1D, .set [0]), (0x9F, .set [0]), (0xCE, .set [n.toUInt8 &&& 0xF0]), (0x433, .set [0])]⟩⟩]
theorem low_ok : late.familiesOk landHints .top 0xDD47 0xDD5E 0xF5 lowFam = true := by native_decide
def lowLandJ : Joint late := stretchJoint late low_ok landW [(0x0E, .set [8]), (0xCE, lowV)] ([3, 8].map fun g => (0x0E, .set [g]) :: (0xCE, .set [0xA0, 0xB0]) :: rested)
  (by native_decide) (by decide) (fun _ => True) fun r _ _ k => by
    have hc := mem_bytes.1 (k (0xCE, lowV) (by simp))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := UInt8.le_iff_toNat_le.1 hc.1; have h2 := UInt8.lt_iff_toNat_lt.1 hc.2
    refine ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨(r 0xCE).toNat, List.mem_filter.2 ⟨List.mem_range.2 (r 0xCE).toNat_lt, ?_⟩, rfl⟩, fun d hd => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact k _ (by simp)
      · rw [List.mem_singleton.1 hd]; simp [VS.mem]

/-- `j`, where `req` is known in front of it. -/
def seen (j : Joint late) (req : Cells) : Joint late where
  cut := { j.cut with pre := fun b => j.cut.pre b && req.all fun d => (known Smb.Level.Surface.late.G b d.1).sub d.2 }
  eff a b := j.eff a b ∧ Has req a
  need := j.need
  sound := fun {x c} hpc hpre f hn => by
    simp only [Bool.and_eq_true, List.all_eq_true] at hpre
    exact (j.sound hpc hpre.1 f hn).mono fun c' ⟨a, b, e⟩ => ⟨a, ⟨b, fun d hd => VS.sub_sound (hpre.2 d hd) (known_mem f.hold d.1)⟩, e⟩

/-- `flying`, and which part of him is looked at (`$EB`). -/
def probing : Follow := { flying with held := 0xEB :: flying.held }
/-- The push from his feet (`$DD41`, at the level `$F5`), and the one from his sides, which start at `$DD5E`: there `$EB` has been counted on. -/
def footPushJ : Joint late := pushJ.atLevel 0xF5
def sideEB : Cells := [(0xEB, .set [3, 5, 0xA, 0xC, 0x11, 0x13])]
def sidePushJ : Joint late := seen pushJ sideEB

end Smb.Level.Surface.Falling

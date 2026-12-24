import Smb.Level.Surface.StrollPoleTables

/-!
# On the pole with `$0E` = 5, with the screen's left edge from `$B7C` to `$B7F`

`StrollPoleTables` has the edges from `$B80` on. With these four he still comes off at pixel `$C6B`: there he is at most 239 pixels from the screen's left edge. The tables here are
the same for one more `shot`, and `stays_all` to `off_block_all` put the two together, for `allShots`.
-/
namespace Smb.Level.Surface.Home
open Smb.Abs Smb.Sum Smb.Level.Play

/-- The screen's left edge from `$B7C` to `$B7F`. -/
def edgeShot : Cells := [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, .set (ups 0x7C 0x7F)), (0x71D, .set (ups 0x7B 0x7E))]
def allShots : List Cells := edgeShot :: shots

theorem casesOk_append {A : Area} {hints : String} {pc e : UInt16} {s : UInt8} {w : List (UInt16 × UInt16)} {l m : List (Cells × Cells)}
    (h : A.casesOk hints pc e s w l = true) (h' : A.casesOk hints pc e s w m = true) : A.casesOk hints pc e s w (l ++ m) = true := by
  simp only [Area.casesOk, Bool.and_eq_true, List.all_append] at *
  exact ⟨h.1, h.2, h'.2⟩

def staysAt (sc : Cells) : List (Cells × Cells) := spots.flatMap fun p => highUps.map fun ys => (clingPre sc p ys waits24, clingPost p.1 p.2)
def goesAt (sc : Cells) : List (Cells × Cells) := spots.flatMap fun p => highUps.map fun ys => (clingPre sc p ys [0], (0x789, .set [0x18]) :: clingPost (onward p.1) 2)
def poleAirAt (sc : Cells) : List (Cells × Cells) := spots.flatMap fun p => lowerAir.map fun ys => (poleFeetPre sc p.1 p.2 ys, stillOn p.1 p.2)
def poleBlockAt (sc : Cells) : List (Cells × Cells) := spots.map fun p => (poleFeetPre sc p.1 p.2 (ups 0xA0 0xA4), (0xCE, .set [0xA0]) :: stillOn p.1 p.2)
def offAirAt (sc : Cells) : List (Cells × Cells) := lowerAir.map fun ys => (poleFeetPre sc 0x6B 2 ys, openAir)
def offBlockAt (sc : Cells) : Cells × Cells := (poleFeetPre sc 0x6B 2 (ups 0xA0 0xA4), stoodAt 0xA0)

set_option maxRecDepth 100000 in
theorem stays_edge : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 staysRanges (staysAt edgeShot) = true := by native_decide
set_option maxRecDepth 100000 in
theorem goes_edge : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 goesRanges (goesAt edgeShot) = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole_air_edge : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleAirRanges (poleAirAt edgeShot) = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole_block_edge : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleFeetRanges (poleBlockAt edgeShot) = true := by native_decide
theorem off_air_edge : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 stayRanges (offAirAt edgeShot) = true := by native_decide
theorem off_block_edge : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 footRanges [offBlockAt edgeShot] = true := by native_decide

section
attribute [local irreducible] last shots edgeShot clingPre poleFeetPre holdHints poleFeetHints

theorem stays_all : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 staysRanges (allShots.flatMap staysAt) = true := by
  show last.casesOk _ _ _ _ _ (staysAt edgeShot ++ shots.flatMap staysAt) = true
  exact casesOk_append stays_edge stays_table
theorem goes_all : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 goesRanges (allShots.flatMap goesAt) = true := by
  show last.casesOk _ _ _ _ _ (goesAt edgeShot ++ shots.flatMap goesAt) = true
  exact casesOk_append goes_edge goes_table
theorem pole_air_all : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleAirRanges (allShots.flatMap poleAirAt) = true := by
  show last.casesOk _ _ _ _ _ (poleAirAt edgeShot ++ shots.flatMap poleAirAt) = true
  exact casesOk_append pole_air_edge pole_air_table
theorem pole_block_all : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleFeetRanges (allShots.flatMap poleBlockAt) = true := by
  show last.casesOk _ _ _ _ _ (poleBlockAt edgeShot ++ shots.flatMap poleBlockAt) = true
  exact casesOk_append pole_block_edge pole_block_table
theorem off_air_all : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 stayRanges (allShots.flatMap offAirAt) = true := by
  show last.casesOk _ _ _ _ _ (offAirAt edgeShot ++ shots.flatMap offAirAt) = true
  exact casesOk_append off_air_edge off_air_table
theorem off_block_all : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 footRanges (allShots.map offBlockAt) = true := by
  show last.casesOk _ _ _ _ _ ([offBlockAt edgeShot] ++ shots.map offBlockAt) = true
  exact casesOk_append off_block_edge off_block_table
end

#print axioms off_block_all
end Smb.Level.Surface.Home

import Smb.Level.Surface.VoidWay

/-!
# Hints for the first halves in `soonV`, where he can hit the blocks

`$DC64` follows the hit of a block (`$BCED`) inside itself. So it is called once for each case of the two slots, and restores their relations where it returns. In between, the states in which a slot is at rest are
kept apart from the others.
-/
namespace Smb.Level.Surface.Void
open Bed

def hitHints : String := "\nforkrel dc64 8\nforkrel dc64 9\n" ++
  String.join (["26", "27"].flatMap fun c => ["dc64 dfc0", "bced be70", "e40b e431"].map fun s => "splitcb " ++ c ++ " " ++ s ++ " 1\n")
def playHints : String := Open.headOf ++ hitHints
def acheHints : String := nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints ++ hitHints

end Smb.Level.Surface.Void

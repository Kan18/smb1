import Smb.Level.Surface.FairWhole
import Smb.Level.Surface.HitHalf
import Smb.Level.Surface.HitElse

/-!
# The second half of a frame of normal control is there

`later` and `later_else`: `Later` and `LaterElse` of `FairWhole`, from `Hits.half_sound` and `Hits.half_else`.
-/
namespace Smb.Level.Surface.Falling

theorem later : Later := fun h0 h1 _ h b H M => Hits.half_sound h0 h1 h b H M

theorem later_else : LaterElse := fun h0 h1 _ h b H M => Hits.half_else h0 h1 h b H M

/-- **`Sound` is carried from the exit pipe on**, given the slow check. -/
theorem sound_carried_of (ok : runOk = true) : Smb.Level.Surface.Unit.Carried Airborne := sound_carried ok later later_else

#print axioms sound_carried_of
end Smb.Level.Surface.Falling

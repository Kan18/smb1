import Smb.RoomSearch

/-!
# The bonus room's search, run

110 frames from the first control, about 17 minutes compiled: what `search_step` asks for. This module imports only the search.
-/
namespace Smb.Goal.BonusFaithDP

theorem room_search_ok : runFromS 2 BonusDP.T0 0 (layerS 2 0) = true := by native_decide

end Smb.Goal.BonusFaithDP

/-! Executable definitions (library `SmbExec`, compiled): moved here from `Smb.Model.Play.Ram` without change. Definitions only. -/
namespace Smb.Model.Play

abbrev Ram := UInt16 → UInt8

/-- Write `v` at `a`. -/
def Ram.set (r : Ram) (a : UInt16) (v : UInt8) : Ram := fun i => if i = a then v else r i

end Smb.Model.Play

import Smb.Exec.Play.RomData

/-! The cartridge's PRG as the routines read it, from the copy (`Smb.Exec.Play.prg`); `Smb.Sim.ExecEq.cart_eq`. -/
namespace Smb.Exec.Play

/-- The cartridge's PRG as the routines read it (as `Smb.Model.Play.cart`, on the copy). -/
def cart : UInt16 → UInt8 := fun a => prg.get! (a &&& 0x7FFF).toNat

end Smb.Exec.Play

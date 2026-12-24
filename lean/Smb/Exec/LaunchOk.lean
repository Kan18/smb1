import Smb.Exec.Launch

/-!
# The launch check, run natively

This module is in the compiled library `Smb`, like `Smb.Exec.Launch`: Lake then loads that module's own dylib here (a
module of another library would load only the library's shared dylib, which links just the modules `Smb.lean` reaches, so
`native_decide` there would interpret the check).
-/
namespace Smb.Exec.Launch

theorem launch_ok : verified starts goal frames = true := by native_decide

end Smb.Exec.Launch

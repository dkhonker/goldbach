module
public import ExtractCertifiedBox
public import SideProfile.ProfileTape1positive
public import SideProfile.ProfileTape1touching
public import SideLow.ProfileTape2positive
public import SideProfile.ProfileTape2touching
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr
namespace R32S0Four
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem shape_ProfileTape1positive : expression ProfileTape1positive.tape.fetch 152=profileExpr 1 (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) false false := by decide +kernel
theorem shape_ProfileTape1touching : expression ProfileTape1touching.tape.fetch 152=profileExpr 1 (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) true false := by decide +kernel
theorem shape_ProfileTape2positive : expression ProfileTape2positive.tape.fetch 192=profileExpr 2 (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) false false := by decide +kernel
theorem shape_ProfileTape2touching : expression ProfileTape2touching.tape.fetch 189=profileExpr 2 (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) true false := by decide +kernel
end R32S0Four

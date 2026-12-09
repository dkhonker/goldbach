module

public import SideProfile.ProfileTape1touching
public import SideProfile.ScaledBinding
public import SideProfile.ProfileFormula

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape1touching
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem formula : expression tape.fetch 178 = profilePriceExpr 1 true := by decide +kernel
#print axioms formula
end ProfileTape1touching

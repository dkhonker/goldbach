module

import all Init.Data.Array.Basic
public import SideProfile.ProfileG2R12N2BatchPiece02

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar12 : (profilePriceExpr 1 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 184 (by decide +kernel) _ ProfileTape1positive.formula cap12
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 100000000 1 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v12,args12,val,scale]
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 100000000 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
#print axioms row12
end ProfileG2R12N2

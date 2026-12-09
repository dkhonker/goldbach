module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R52N4BatchPiece03

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar52 : (profilePriceExpr 1 false).real (fun i => val (v52 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked52 184 (by decide +kernel) _ ProfileTape1positive.formula cap52
theorem row52 : profilePrice (val (v52 0)) (val (v52 1)) (val (v52 2)) (val (v52 3)) 100000000 1 (val (v52 5)) (val (v52 6)) (val (v52 7)) (val (v52 8)) ≤ 0.315 := by
  have h := scalar52
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v52,args52,val,scale]
theorem scalar53 : (profilePriceExpr 1 false).real (fun i => val (v53 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked53 184 (by decide +kernel) _ ProfileTape1positive.formula cap53
theorem row53 : profilePrice (val (v53 0)) (val (v53 1)) (val (v53 2)) (val (v53 3)) 100000000 1 (val (v53 5)) (val (v53 6)) (val (v53 7)) (val (v53 8)) ≤ 0.315 := by
  have h := scalar53
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v53,args53,val,scale]
theorem scalar54 : (profilePriceExpr 1 false).real (fun i => val (v54 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked54 184 (by decide +kernel) _ ProfileTape1positive.formula cap54
theorem row54 : profilePrice (val (v54 0)) (val (v54 1)) (val (v54 2)) (val (v54 3)) 100000000 1 (val (v54 5)) (val (v54 6)) (val (v54 7)) (val (v54 8)) ≤ 0.315 := by
  have h := scalar54
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v54,args54,val,scale]
theorem scalar55 : (profilePriceExpr 1 false).real (fun i => val (v55 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked55 184 (by decide +kernel) _ ProfileTape1positive.formula cap55
theorem row55 : profilePrice (val (v55 0)) (val (v55 1)) (val (v55 2)) (val (v55 3)) 100000000 1 (val (v55 5)) (val (v55 6)) (val (v55 7)) (val (v55 8)) ≤ 0.315 := by
  have h := scalar55
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v55,args55,val,scale]
#print axioms row52
end ProfileG0R52N4

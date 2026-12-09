module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R97N5BatchPiece03

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar97 : (profilePriceExpr 1 false).real (fun i => val (v97 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked97 184 (by decide +kernel) _ ProfileTape1positive.formula cap97
theorem row97 : profilePrice (val (v97 0)) (val (v97 1)) (val (v97 2)) (val (v97 3)) 4047962620 1 (val (v97 5)) (val (v97 6)) (val (v97 7)) (val (v97 8)) ≤ 0.315 := by
  have h := scalar97
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v97,args97,val,scale]
theorem scalar98 : (profilePriceExpr 1 false).real (fun i => val (v98 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked98 184 (by decide +kernel) _ ProfileTape1positive.formula cap98
theorem row98 : profilePrice (val (v98 0)) (val (v98 1)) (val (v98 2)) (val (v98 3)) 4047962620 1 (val (v98 5)) (val (v98 6)) (val (v98 7)) (val (v98 8)) ≤ 0.315 := by
  have h := scalar98
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v98,args98,val,scale]
theorem scalar99 : (profilePriceExpr 1 false).real (fun i => val (v99 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked99 184 (by decide +kernel) _ ProfileTape1positive.formula cap99
theorem row99 : profilePrice (val (v99 0)) (val (v99 1)) (val (v99 2)) (val (v99 3)) 4047962620 1 (val (v99 5)) (val (v99 6)) (val (v99 7)) (val (v99 8)) ≤ 0.315 := by
  have h := scalar99
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v99,args99,val,scale]
theorem scalar100 : (profilePriceExpr 1 false).real (fun i => val (v100 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked100 184 (by decide +kernel) _ ProfileTape1positive.formula cap100
theorem row100 : profilePrice (val (v100 0)) (val (v100 1)) (val (v100 2)) (val (v100 3)) 4047962620 1 (val (v100 5)) (val (v100 6)) (val (v100 7)) (val (v100 8)) ≤ 0.315 := by
  have h := scalar100
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v100,args100,val,scale]
theorem scalar101 : (profilePriceExpr 1 false).real (fun i => val (v101 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked101 184 (by decide +kernel) _ ProfileTape1positive.formula cap101
theorem row101 : profilePrice (val (v101 0)) (val (v101 1)) (val (v101 2)) (val (v101 3)) 4047962620 1 (val (v101 5)) (val (v101 6)) (val (v101 7)) (val (v101 8)) ≤ 0.315 := by
  have h := scalar101
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v101,args101,val,scale]
#print axioms row97
end ProfileG1R97N5

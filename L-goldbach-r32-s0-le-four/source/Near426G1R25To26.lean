module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG1R25N12Batch
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG1R25N12
private theorem nearBox_25 : boxProfile 4047962620 1 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 569 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked25 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v25,args25,val,scale]
theorem nearPrice_25 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=569) (F:=(5000000/8858476809:ℝ)) (P:=(3414565031247872/6045575033935546875:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v25,args25,val,scale]) nearBox_25 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v25 7)) (L:=(13863031/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v25,args25,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v25 7)) (T:=(24762675339/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v25,args25,val,scale]) (by norm_num)
      (by right;norm_num [v25,args25,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne25 : Between (Near426Price 100000000 4047962620) pieces1 25 26 := by
  apply Between.one
  have shape : pieces1[25]! = (⟨8254225113,8880983251,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_25
  norm_num [Near426Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
end ProfileG1R25N12
namespace Near426G1R25To26
theorem span : Between (Near426Price 100000000 4047962620) pieces1 25 26 := ProfileG1R25N12.nearOne25
#print axioms span
end Near426G1R25To26

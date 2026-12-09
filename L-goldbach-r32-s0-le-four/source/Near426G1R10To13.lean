module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG1R0N12Batch
public import SideLow.ProfileG1R12N1Scalar
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG1R0N12
private theorem nearBox_10 : boxProfile 4047962620 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 493 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked10 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v10,args10,val,scale]
theorem nearPrice_10 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=493) (F:=(2500000/2370735369:ℝ)) (P:=(3414565031247872/1731990919189453125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v10,args10,val,scale]) nearBox_10 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v10 7)) (L:=(3710071/5000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v10,args10,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v10 7)) (T:=(7094234805/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v10,args10,val,scale]) (by norm_num)
      (by right;norm_num [v10,args10,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne10 : Between (Near426Price 100000000 4047962620) pieces1 10 11 := by
  apply Between.one
  have shape : pieces1[10]! = (⟨2364744935,2697358278,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_10
  norm_num [Near426Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_11 : boxProfile 4047962620 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 524 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked11 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v11,args11,val,scale]
theorem nearPrice_11 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=524) (F:=(5000000/5063959341:ℝ)) (P:=(1707282515623936/987802103759765625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v11,args11,val,scale]) nearBox_11 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v11 7)) (L:=(7924819/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v11,args11,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v11 7)) (T:=(4046037417/1073741824:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v11,args11,val,scale]) (by norm_num)
      (by right;norm_num [v11,args11,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne11 : Between (Near426Price 100000000 4047962620) pieces1 11 12 := by
  apply Between.one
  have shape : pieces1[11]! = (⟨2697358278,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_11
  norm_num [Near426Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R12N1
private theorem nearBox_12 : boxProfile 4047962620 2 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 527 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked12 192 (by decide +kernel)
    2 4047962620 false R32S0Four.shape_ProfileTape2positive
  all_goals first | exact (by decide +kernel) | norm_num [v12,args12,val,scale]
theorem nearPrice_12 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=527) (F:=(5000000/5696459433:ℝ)) (P:=(213410314452992/156246224853515625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v12,args12,val,scale]) nearBox_12 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v12 7)) (L:=(8914647/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v12,args12,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v12 7)) (T:=(639984537/134217728:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v12,args12,val,scale]) (by norm_num)
      (by right;norm_num [v12,args12,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne12 : Between (Near426Price 100000000 4047962620) pieces1 12 13 := by
  apply Between.one
  have shape : pieces1[12]! = (⟨3413250864,4202438405,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_12
  norm_num [Near426Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
end ProfileG1R12N1
namespace Near426G1R10To13
theorem span : Between (Near426Price 100000000 4047962620) pieces1 10 13 := (Between.join ProfileG1R0N12.nearOne10 (Between.join ProfileG1R0N12.nearOne11 ProfileG1R12N1.nearOne12))
#print axioms span
end Near426G1R10To13

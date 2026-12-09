module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG1R0N12Batch
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG1R0N12
private theorem nearBox_5 : boxProfile 4047962620 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 521 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked5 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v5,args5,val,scale]
theorem nearPrice_5 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=521) (F:=(57981582/44505340925:ℝ)) (P:=(1707282515623936/338554937255859375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v5,args5,val,scale]) nearBox_5 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v5 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v5 7)) (T:=(1386721023/1073741824:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v5,args5,val,scale]) (by norm_num)
      (by right;norm_num [v5,args5,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne5 : Between (Near426Price 100000000 4047962620) pieces1 5 6 := by
  apply Between.one
  have shape : pieces1[5]! = (⟨924480682,1185161320,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_5
  norm_num [Near426Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_6 : boxProfile 4047962620 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 511 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked6 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v6,args6,val,scale]
theorem nearPrice_6 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=511) (F:=(57981582/44505340925:ℝ)) (P:=(426820628905984/108504759521484375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v6,args6,val,scale]) nearBox_6 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v6 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v6 7)) (T:=(444435495/268435456:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v6,args6,val,scale]) (by norm_num)
      (by right;norm_num [v6,args6,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne6 : Between (Near426Price 100000000 4047962620) pieces1 6 7 := by
  apply Between.one
  have shape : pieces1[6]! = (⟨1185161320,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_6
  norm_num [Near426Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_7 : boxProfile 4047962620 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 504 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked7 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v7,args7,val,scale]
theorem nearPrice_7 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=504) (F:=(57981582/44505340925:ℝ)) (P:=(853641257811968/267125504150390625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v7,args7,val,scale]) nearBox_7 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v7 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v7 7)) (T:=(1094146065/536870912:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v7,args7,val,scale]) (by norm_num)
      (by right;norm_num [v7,args7,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne7 : Between (Near426Price 100000000 4047962620) pieces1 7 8 := by
  apply Between.one
  have shape : pieces1[7]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_7
  norm_num [Near426Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_8 : boxProfile 4047962620 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 498 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked8 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v8,args8,val,scale]
theorem nearPrice_8 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=498) (F:=(1250000/1018619037:ℝ)) (P:=(3414565031247872/1278977947998046875:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v8,args8,val,scale]) nearBox_8 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v8 7)) (L:=(1594083/2500000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v8,args8,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v8 7)) (T:=(5238693675/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v8,args8,val,scale]) (by norm_num)
      (by right;norm_num [v8,args8,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne8 : Between (Near426Price 100000000 4047962620) pieces1 8 9 := by
  apply Between.one
  have shape : pieces1[8]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_8
  norm_num [Near426Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_9 : boxProfile 4047962620 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 495 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked9 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v9,args9,val,scale]
theorem nearPrice_9 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=495) (F:=(5000000/4412461779:ℝ)) (P:=(1707282515623936/749982955810546875:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v9,args9,val,scale]) nearBox_9 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v9 7)) (L:=(6905261/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v9,args9,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v9 7)) (T:=(3071930187/1073741824:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v9,args9,val,scale]) (by norm_num)
      (by right;norm_num [v9,args9,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne9 : Between (Near426Price 100000000 4047962620) pieces1 9 10 := by
  apply Between.one
  have shape : pieces1[9]! = (⟨2047953458,2364744935,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_9
  norm_num [Near426Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace Near426G1R5To10
theorem span : Between (Near426Price 100000000 4047962620) pieces1 5 10 := (Between.join (Between.join ProfileG1R0N12.nearOne5 ProfileG1R0N12.nearOne6) (Between.join ProfileG1R0N12.nearOne7 (Between.join ProfileG1R0N12.nearOne8 ProfileG1R0N12.nearOne9)))
#print axioms span
end Near426G1R5To10

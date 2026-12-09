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
private theorem nearBox_0 : boxProfile 4047962620 2 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 482 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked0 189 (by decide +kernel)
    2 4047962620 true R32S0Four.shape_ProfileTape2touching
  all_goals first | exact (by decide +kernel) | norm_num [v0,args0,val,scale]
theorem nearPrice_0 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=482) (F:=(57981582/44505340925:ℝ)) (P:=(814095743/125000000000:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v0,args0,val,scale]) nearBox_0 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v0 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v0 7)) (T:=1) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v0,args0,val,scale]) (by norm_num)
      (by left;norm_num [v0,args0,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne0 : Between (Near426Price 100000000 4047962620) pieces1 0 1 := by
  apply Between.one
  have shape : pieces1[0]! = (⟨0,214508281,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_0
  norm_num [Near426Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_1 : boxProfile 4047962620 2 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 518 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked1 192 (by decide +kernel)
    2 4047962620 false R32S0Four.shape_ProfileTape2positive
  all_goals first | exact (by decide +kernel) | norm_num [v1,args1,val,scale]
theorem nearPrice_1 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=518) (F:=(57981582/44505340925:ℝ)) (P:=(814095743/125000000000:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v1,args1,val,scale]) nearBox_1 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v1 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v1 7)) (T:=1) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v1,args1,val,scale]) (by norm_num)
      (by left;norm_num [v1,args1,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne1 : Between (Near426Price 100000000 4047962620) pieces1 1 2 := by
  apply Between.one
  have shape : pieces1[1]! = (⟨214508281,439729987,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_1
  norm_num [Near426Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_2 : boxProfile 4047962620 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 520 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked2 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v2,args2,val,scale]
theorem nearPrice_2 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=520) (F:=(57981582/44505340925:ℝ)) (P:=(814095743/125000000000:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v2,args2,val,scale]) nearBox_2 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v2 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v2 7)) (T:=1) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v2,args2,val,scale]) (by norm_num)
      (by left;norm_num [v2,args2,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne2 : Between (Near426Price 100000000 4047962620) pieces1 2 3 := by
  apply Between.one
  have shape : pieces1[2]! = (⟨439729987,556524554,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_2
  norm_num [Near426Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_3 : boxProfile 4047962620 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 516 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked3 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v3,args3,val,scale]
theorem nearPrice_3 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=516) (F:=(57981582/44505340925:ℝ)) (P:=(814095743/125000000000:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v3,args3,val,scale]) nearBox_3 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v3 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v3 7)) (T:=1) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v3,args3,val,scale]) (by norm_num)
      (by left;norm_num [v3,args3,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne3 : Between (Near426Price 100000000 4047962620) pieces1 3 4 := by
  apply Between.one
  have shape : pieces1[3]! = (⟨556524554,676200188,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_3
  norm_num [Near426Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace ProfileG1R0N12
private theorem nearBox_4 : boxProfile 4047962620 2 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 519 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked4 192 (by decide +kernel)
    2 4047962620 false R32S0Four.shape_ProfileTape2positive
  all_goals first | exact (by decide +kernel) | norm_num [v4,args4,val,scale]
theorem nearPrice_4 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=519) (F:=(57981582/44505340925:ℝ)) (P:=(814095743/125000000000:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v4,args4,val,scale]) nearBox_4 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=4047962620) (a:=42.6) (c:=30) (l:=val (v4 7)) (Z:=(57981582/25:ℝ)) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inl (by norm_num))
    norm_num at aux ⊢;exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v4 7)) (T:=1) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v4,args4,val,scale]) (by norm_num)
      (by left;norm_num [v4,args4,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne4 : Between (Near426Price 100000000 4047962620) pieces1 4 5 := by
  apply Between.one
  have shape : pieces1[4]! = (⟨676200188,924480682,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_4
  norm_num [Near426Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
namespace Near426G1R0To5
theorem span : Between (Near426Price 100000000 4047962620) pieces1 0 5 := (Between.join (Between.join ProfileG1R0N12.nearOne0 ProfileG1R0N12.nearOne1) (Between.join ProfileG1R0N12.nearOne2 (Between.join ProfileG1R0N12.nearOne3 ProfileG1R0N12.nearOne4)))
#print axioms span
end Near426G1R0To5

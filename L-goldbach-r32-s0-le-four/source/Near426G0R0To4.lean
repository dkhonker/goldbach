module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG0R0N4Scalar
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG0R0N4
private theorem nearBox_0 : boxProfile 100000000 1 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 1170 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked0 152 (by decide +kernel)
    1 100000000 true R32S0Four.shape_ProfileTape1touching
  all_goals first | exact (by decide +kernel) | norm_num [v0,args0,val,scale]
theorem nearPrice_0 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=1170) (F:=(426000/1780213637:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v0,args0,val,scale]) nearBox_0 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=100000000) (a:=42.6) (c:=30) (l:=val (v0 7)) (Z:=426000) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inr (by
      have hq : Real.sqrt ((100000000:ℕ):ℝ)≤10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      push_cast at hq ⊢; linarith only [hq]))
    norm_num at aux ⊢;exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne0 : Between (Near426Price 1 100000000) pieces0 0 1 := by
  apply Between.one
  have shape : pieces0[0]! = (⟨0,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_0
  norm_num [Near426Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
end ProfileG0R0N4
namespace ProfileG0R0N4
private theorem nearBox_1 : boxProfile 100000000 1 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 1020 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked1 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v1,args1,val,scale]
theorem nearPrice_1 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=1020) (F:=(426000/1780213637:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v1,args1,val,scale]) nearBox_1 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=100000000) (a:=42.6) (c:=30) (l:=val (v1 7)) (Z:=426000) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inr (by
      have hq : Real.sqrt ((100000000:ℕ):ℝ)≤10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      push_cast at hq ⊢; linarith only [hq]))
    norm_num at aux ⊢;exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne1 : Between (Near426Price 1 100000000) pieces0 1 2 := by
  apply Between.one
  have shape : pieces0[1]! = (⟨5072425032,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_1
  norm_num [Near426Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
end ProfileG0R0N4
namespace ProfileG0R0N4
private theorem nearBox_2 : boxProfile 100000000 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 1336 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked2 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v2,args2,val,scale]
theorem nearPrice_2 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=1336) (F:=(426000/1780213637:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v2,args2,val,scale]) nearBox_2 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=100000000) (a:=42.6) (c:=30) (l:=val (v2 7)) (Z:=426000) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inr (by
      have hq : Real.sqrt ((100000000:ℕ):ℝ)≤10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      push_cast at hq ⊢; linarith only [hq]))
    norm_num at aux ⊢;exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne2 : Between (Near426Price 1 100000000) pieces0 2 3 := by
  apply Between.one
  have shape : pieces0[2]! = (⟨16135465114,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_2
  norm_num [Near426Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
end ProfileG0R0N4
namespace ProfileG0R0N4
private theorem nearBox_3 : boxProfile 100000000 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 1935 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked3 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v3,args3,val,scale]
theorem nearPrice_3 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=1935) (F:=(426000/1780213637:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v3,args3,val,scale]) nearBox_3 (by norm_num) _ _ (by norm_num)
  · have hE : (1780213637:ℝ)≤Real.exp (42.6/2) := by
      apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1780213637)).mp
      have hh := upper_log_certificate 21 (3/10) 1780213637 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
      norm_num at hh ⊢; exact hh
    have aux := factor_head_cap (Q:=100000000) (a:=42.6) (c:=30) (l:=val (v3 7)) (Z:=426000) (E:=1780213637) (by norm_num) hE (by norm_num) (Or.inr (by
      have hq : Real.sqrt ((100000000:ℕ):ℝ)≤10000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      push_cast at hq ⊢; linarith only [hq]))
    norm_num at aux ⊢;exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne3 : Between (Near426Price 1 100000000) pieces0 3 4 := by
  apply Between.one
  have shape : pieces0[3]! = (⟨40264132377,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_3
  norm_num [Near426Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
end ProfileG0R0N4
namespace Near426G0R0To4
theorem span : Between (Near426Price 1 100000000) pieces0 0 4 := (Between.join (Between.join ProfileG0R0N4.nearOne0 ProfileG0R0N4.nearOne1) (Between.join ProfileG0R0N4.nearOne2 ProfileG0R0N4.nearOne3))
#print axioms span
end Near426G0R0To4

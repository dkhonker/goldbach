module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG0R4N12Batch
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG0R4N12
private theorem nearBox_4 : boxProfile 100000000 1 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 1921 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked4 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v4,args4,val,scale]
theorem nearPrice_4 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=1921) (F:=(5000000/29716892451:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v4,args4,val,scale]) nearBox_4 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=100000000) (l:=val (v4 7)) (L:=(46505309/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v4,args4,val,scale])
    norm_num at aux ⊢; exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne4 : Between (Near426Price 1 100000000) pieces0 4 5 := by
  apply Between.one
  have shape : pieces0[4]! = (⟨92889141385,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_4
  norm_num [Near426Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
namespace ProfileG0R4N12
private theorem nearBox_5 : boxProfile 100000000 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 2166 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked5 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v5,args5,val,scale]
theorem nearPrice_5 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=2166) (F:=(20000/145527777:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v5,args5,val,scale]) nearBox_5 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=100000000) (l:=val (v5 7)) (L:=(227743/40000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v5,args5,val,scale])
    norm_num at aux ⊢; exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne5 : Between (Near426Price 1 100000000) pieces0 5 6 := by
  apply Between.one
  have shape : pieces0[5]! = (⟨139229082483,207665127256,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_5
  norm_num [Near426Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
namespace ProfileG0R4N12
private theorem nearBox_6 : boxProfile 100000000 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 2141 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked6 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v6,args6,val,scale]
theorem nearPrice_6 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=2141) (F:=(5000000/44432700777:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v6,args6,val,scale]) nearBox_6 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=100000000) (l:=val (v6 7)) (L:=(69534743/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v6,args6,val,scale])
    norm_num at aux ⊢; exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne6 : Between (Near426Price 1 100000000) pieces0 6 7 := by
  apply Between.one
  have shape : pieces0[6]! = (⟨207665127256,229366156257,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_6
  norm_num [Near426Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
namespace ProfileG0R4N12
private theorem nearBox_7 : boxProfile 100000000 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 2067 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked7 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v7,args7,val,scale]
theorem nearPrice_7 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=2067) (F:=(5000000/46696635603:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v7,args7,val,scale]) nearBox_7 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=100000000) (l:=val (v7 7)) (L:=(73077677/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v7,args7,val,scale])
    norm_num at aux ⊢; exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne7 : Between (Near426Price 1 100000000) pieces0 7 8 := by
  apply Between.one
  have shape : pieces0[7]! = (⟨229366156257,253288993382,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_7
  norm_num [Near426Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
namespace ProfileG0R4N12
private theorem nearBox_8 : boxProfile 100000000 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 2177 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked8 152 (by decide +kernel)
    1 100000000 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v8,args8,val,scale]
theorem nearPrice_8 : profilePrice 42.6 46.052 30 1 100000000 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=2177) (F:=(2500000/24535736037:ℝ)) (P:=(12/125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v8,args8,val,scale]) nearBox_8 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=100000000) (l:=val (v8 7)) (L:=(38397083/5000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v8,args8,val,scale])
    norm_num at aux ⊢; exact aux
  · unfold principalAt
    calc min _ _ ≤ (0.096:ℝ) := min_le_left _ _
         _ ≤ _ := by norm_num
theorem nearOne8 : Between (Near426Price 1 100000000) pieces0 8 9 := by
  apply Between.one
  have shape : pieces0[8]! = (⟨253288993382,279661113157,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_8
  norm_num [Near426Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
namespace Near426G0R4To9
theorem span : Between (Near426Price 1 100000000) pieces0 4 9 := (Between.join (Between.join ProfileG0R4N12.nearOne4 ProfileG0R4N12.nearOne5) (Between.join ProfileG0R4N12.nearOne6 (Between.join ProfileG0R4N12.nearOne7 ProfileG0R4N12.nearOne8)))
#print axioms span
end Near426G0R4To9

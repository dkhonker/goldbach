module
public import ExtractAllBoxShapes
public import RepriceFromInterior
public import SideLow.ProfileG1R13N12Batch
public import Near426Piece
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr GoldbachEnergy.Profile
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace ProfileG1R13N12
private theorem nearBox_13 : boxProfile 4047962620 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 506 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked13 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v13,args13,val,scale]
theorem nearPrice_13 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=506) (F:=(1000000/1264158621:ℝ)) (P:=(3414565031247872/3077957816162109375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v13,args13,val,scale]) nearBox_13 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v13 7)) (L:=(1978339/2000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v13,args13,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v13 7)) (T:=(12607315215/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v13,args13,val,scale]) (by norm_num)
      (by right;norm_num [v13,args13,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne13 : Between (Near426Price 100000000 4047962620) pieces1 13 14 := by
  apply Between.one
  have shape : pieces1[13]! = (⟨4202438405,4626833697,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_13
  norm_num [Near426Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_14 : boxProfile 4047962620 1 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 511 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked14 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v14,args14,val,scale]
theorem nearPrice_14 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=511) (F:=(1000000/1326456009:ℝ)) (P:=(3414565031247872/3388794211669921875:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v14,args14,val,scale]) nearBox_14 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v14 7)) (L:=(2075831/2000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v14,args14,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v14 7)) (T:=(13880501091/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v14,args14,val,scale]) (by norm_num)
      (by right;norm_num [v14,args14,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne14 : Between (Near426Price 100000000 4047962620) pieces1 14 15 := by
  apply Between.one
  have shape : pieces1[14]! = (⟨4626833697,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_14
  norm_num [Near426Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_15 : boxProfile 4047962620 1 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 518 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked15 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v15,args15,val,scale]
theorem nearPrice_15 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=518) (F:=(1000000/1388860749:ℝ)) (P:=(14717952720896/16013599365234375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v15,args15,val,scale]) nearBox_15 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v15 7)) (L:=(2173491/2000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v15,args15,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v15 7)) (T:=(1902159387/268435456:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v15,args15,val,scale]) (by norm_num)
      (by right;norm_num [v15,args15,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne15 : Between (Near426Price 100000000 4047962620) pieces1 15 16 := by
  apply Between.one
  have shape : pieces1[15]! = (⟨5072425032,5540271024,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_15
  norm_num [Near426Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_16 : boxProfile 4047962620 1 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 525 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked16 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v16,args16,val,scale]
theorem nearPrice_16 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=525) (F:=(5000000/7257489147:ℝ)) (P:=(213410314452992/253613480712890625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v16,args16,val,scale]) nearBox_16 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v16 7)) (L:=(11357573/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v16,args16,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v16 7)) (T:=(1038800817/134217728:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v16,args16,val,scale]) (by norm_num)
      (by right;norm_num [v16,args16,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne16 : Between (Near426Price 100000000 4047962620) pieces1 16 17 := by
  apply Between.one
  have shape : pieces1[16]! = (⟨5540271024,6031483165,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_16
  norm_num [Near426Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_17 : boxProfile 4047962620 1 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 517 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked17 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v17,args17,val,scale]
theorem nearPrice_17 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=517) (F:=(40000/60579117:ℝ)) (P:=(3414565031247872/4417590208740234375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v17,args17,val,scale]) nearBox_17 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v17 7)) (L:=(94803/80000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v17,args17,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v17 7)) (T:=(18094449495/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v17,args17,val,scale]) (by norm_num)
      (by right;norm_num [v17,args17,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne17 : Between (Near426Price 100000000 4047962620) pieces1 17 18 := by
  apply Between.one
  have shape : pieces1[17]! = (⟨6031483165,6286213984,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_17
  norm_num [Near426Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_18 : boxProfile 4047962620 1 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 521 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked18 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v18,args18,val,scale]
theorem nearPrice_18 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=521) (F:=(5000000/7730640531:ℝ)) (P:=(106705157226496/143880019775390625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v18,args18,val,scale]) nearBox_18 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v18 7)) (L:=(12098029/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v18,args18,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v18 7)) (T:=(589332561/67108864:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v18,args18,val,scale]) (by norm_num)
      (by right;norm_num [v18,args18,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne18 : Between (Near426Price 100000000 4047962620) pieces1 18 19 := by
  apply Between.one
  have shape : pieces1[18]! = (⟨6286213984,6547228454,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_18
  norm_num [Near426Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace Near426G1R13To19
theorem span : Between (Near426Price 100000000 4047962620) pieces1 13 19 := (Between.join (Between.join ProfileG1R13N12.nearOne13 (Between.join ProfileG1R13N12.nearOne14 ProfileG1R13N12.nearOne15)) (Between.join ProfileG1R13N12.nearOne16 (Between.join ProfileG1R13N12.nearOne17 ProfileG1R13N12.nearOne18)))
#print axioms span
end Near426G1R13To19

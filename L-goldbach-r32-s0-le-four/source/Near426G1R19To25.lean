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
private theorem nearBox_19 : boxProfile 4047962620 1 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 526 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked19 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v19,args19,val,scale]
theorem nearPrice_19 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=526) (F:=(62500/98618787:ℝ)) (P:=(1707282515623936/2397666670166015625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v19,args19,val,scale]) nearBox_19 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v19 7)) (L:=(154333/125000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v19,args19,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v19 7)) (T:=(9820842681/1073741824:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v19,args19,val,scale]) (by norm_num)
      (by right;norm_num [v19,args19,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne19 : Between (Near426Price 100000000 4047962620) pieces1 19 20 := by
  apply Between.one
  have shape : pieces1[19]! = (⟨6547228454,6814681576,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_19
  norm_num [Near426Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_20 : boxProfile 4047962620 2 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 528 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked20 192 (by decide +kernel)
    2 4047962620 false R32S0Four.shape_ProfileTape2positive
  all_goals first | exact (by decide +kernel) | norm_num [v20,args20,val,scale]
theorem nearPrice_20 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=528) (F:=(1000000/1609806501:ℝ)) (P:=(426820628905984/623902732177734375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v20,args20,val,scale]) nearBox_20 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v20 7)) (L:=(2519259/2000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v20,args20,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v20 7)) (T:=(2555505591/268435456:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v20,args20,val,scale]) (by norm_num)
      (by right;norm_num [v20,args20,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne20 : Between (Near426Price 100000000 4047962620) pieces1 20 21 := by
  apply Between.one
  have shape : pieces1[20]! = (⟨6814681576,7088732179,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_20
  norm_num [Near426Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_21 : boxProfile 4047962620 2 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 532 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked21 192 (by decide +kernel)
    2 4047962620 false R32S0Four.shape_ProfileTape2positive
  all_goals first | exact (by decide +kernel) | norm_num [v21,args21,val,scale]
theorem nearPrice_21 : profilePrice 42.6 46.052 30 100000000 4047962620 2 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=532) (F:=(5000000/8209282203:ℝ)) (P:=(3414565031247872/5191942513916015625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v21,args21,val,scale]) nearBox_21 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v21 7)) (L:=(12847077/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v21,args21,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v21 7)) (T:=(21266196537/2147483648:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v21,args21,val,scale]) (by norm_num)
      (by right;norm_num [v21,args21,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne21 : Between (Near426Price 100000000 4047962620) pieces1 21 22 := by
  apply Between.one
  have shape : pieces1[21]! = (⟨7088732179,7369543006,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_21
  norm_num [Near426Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_22 : boxProfile 4047962620 1 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 539 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked22 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v22,args22,val,scale]
theorem nearPrice_22 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=539) (F:=(2500000/4185151587:ℝ)) (P:=(1707282515623936/2698807253173828125:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v22,args22,val,scale]) nearBox_22 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v22 7)) (L:=(6549533/5000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v22,args22,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v22 7)) (T:=(11054314509/1073741824:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v22,args22,val,scale]) (by norm_num)
      (by right;norm_num [v22,args22,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne22 : Between (Near426Price 100000000 4047962620) pieces1 22 23 := by
  apply Between.one
  have shape : pieces1[22]! = (⟨7369543006,7657280820,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_22
  norm_num [Near426Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_23 : boxProfile 4047962620 1 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 544 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked23 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v23,args23,val,scale]
theorem nearPrice_23 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=544) (F:=(5000000/8532144621:ℝ)) (P:=(853641257811968/1402089993896484375:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v23,args23,val,scale]) nearBox_23 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v23 7)) (L:=(13352339/10000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v23,args23,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v23 7)) (T:=(5742960615/536870912:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v23,args23,val,scale]) (by norm_num)
      (by right;norm_num [v23,args23,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne23 : Between (Near426Price 100000000 4047962620) pieces1 23 24 := by
  apply Between.one
  have shape : pieces1[23]! = (⟨7657280820,7952116492,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_23
  norm_num [Near426Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace ProfileG1R13N12
private theorem nearBox_24 : boxProfile 4047962620 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 549 := by
  apply R32S0Four.boxed_from_certified_interior expOK atanOK checked24 152 (by decide +kernel)
    1 4047962620 false R32S0Four.shape_ProfileTape1positive
  all_goals first | exact (by decide +kernel) | norm_num [v24,args24,val,scale]
theorem nearPrice_24 : profilePrice 42.6 46.052 30 100000000 4047962620 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.69 := by
  apply price_of_three_caps (G:=549) (F:=(500000/869485383:ℝ)) (P:=(853641257811968/1456076017822265625:ℝ)) (by norm_num) (by norm_num)
    (by norm_num [v24,args24,val,scale]) nearBox_24 (by norm_num) _ _ (by norm_num)
  · have aux := factor_radius_cap (a:=42.6) (c:=30) (Q:=4047962620) (l:=val (v24 7)) (L:=(1360697/1000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [v24,args24,val,scale])
    norm_num at aux ⊢; exact aux
  · have aux := principal_scalar_cap (b:=46.052) (q₀:=100000000) (l:=val (v24 7)) (T:=(5964087369/536870912:ℝ)) (Z:=(70711/500000000:ℝ))
      (by norm_num) (by norm_num [v24,args24,val,scale]) (by norm_num)
      (by right;norm_num [v24,args24,val,scale])
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    norm_num at aux ⊢;exact aux
theorem nearOne24 : Between (Near426Price 100000000 4047962620) pieces1 24 25 := by
  apply Between.one
  have shape : pieces1[24]! = (⟨7952116492,8254225113,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := nearPrice_24
  norm_num [Near426Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
namespace Near426G1R19To25
theorem span : Between (Near426Price 100000000 4047962620) pieces1 19 25 := (Between.join (Between.join ProfileG1R13N12.nearOne19 (Between.join ProfileG1R13N12.nearOne20 ProfileG1R13N12.nearOne21)) (Between.join ProfileG1R13N12.nearOne22 (Between.join ProfileG1R13N12.nearOne23 ProfileG1R13N12.nearOne24)))
#print axioms span
end Near426G1R19To25

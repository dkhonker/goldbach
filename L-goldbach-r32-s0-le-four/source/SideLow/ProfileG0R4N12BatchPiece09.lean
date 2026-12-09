module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R4N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R4N12
set_option maxRecDepth 65536
theorem one4 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 4 5 := by
  apply Between.one
  have shape : pieces0[4]! = (⟨92889141385,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
theorem one5 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 5 6 := by
  apply Between.one
  have shape : pieces0[5]! = (⟨139229082483,207665127256,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
theorem one6 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 6 7 := by
  apply Between.one
  have shape : pieces0[6]! = (⟨207665127256,229366156257,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
theorem one7 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 7 8 := by
  apply Between.one
  have shape : pieces0[7]! = (⟨229366156257,253288993382,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
theorem one8 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 8 9 := by
  apply Between.one
  have shape : pieces0[8]! = (⟨253288993382,279661113157,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
theorem one9 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 9 10 := by
  apply Between.one
  have shape : pieces0[9]! = (⟨279661113157,308733279550,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
theorem one10 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 10 11 := by
  apply Between.one
  have shape : pieces0[10]! = (⟨308733279550,340781930394,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
theorem one11 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 11 12 := by
  apply Between.one
  have shape : pieces0[11]! = (⟨340781930394,376111805957,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
theorem one12 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 12 13 := by
  apply Between.one
  have shape : pieces0[12]! = (⟨376111805957,415058846608,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
theorem one13 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 13 14 := by
  apply Between.one
  have shape : pieces0[13]! = (⟨415058846608,457993387174,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem one14 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 14 15 := by
  apply Between.one
  have shape : pieces0[14]! = (⟨457993387174,505323678325,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
theorem one15 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 15 16 := by
  apply Between.one
  have shape : pieces0[15]! = (⟨505323678325,557499768508,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 4 16 := (Between.join (Between.join (Between.join one4 (Between.join one5 one6)) (Between.join one7 (Between.join one8 one9))) (Between.join (Between.join one10 (Between.join one11 one12)) (Between.join one13 (Between.join one14 one15))))
#print axioms interval
end ProfileG0R4N12

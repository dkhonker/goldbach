module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R13N12BatchPiece09

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R13N12
set_option maxRecDepth 65536
theorem one13 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 13 14 := by
  apply Between.one
  have shape : pieces1[13]! = (⟨4202438405,4626833697,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem one14 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 14 15 := by
  apply Between.one
  have shape : pieces1[14]! = (⟨4626833697,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
theorem one15 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 15 16 := by
  apply Between.one
  have shape : pieces1[15]! = (⟨5072425032,5540271024,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
theorem one16 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 16 17 := by
  apply Between.one
  have shape : pieces1[16]! = (⟨5540271024,6031483165,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
theorem one17 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 17 18 := by
  apply Between.one
  have shape : pieces1[17]! = (⟨6031483165,6286213984,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
theorem one18 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 18 19 := by
  apply Between.one
  have shape : pieces1[18]! = (⟨6286213984,6547228454,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
theorem one19 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 19 20 := by
  apply Between.one
  have shape : pieces1[19]! = (⟨6547228454,6814681576,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
theorem one20 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 20 21 := by
  apply Between.one
  have shape : pieces1[20]! = (⟨6814681576,7088732179,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
theorem one21 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 21 22 := by
  apply Between.one
  have shape : pieces1[21]! = (⟨7088732179,7369543006,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
theorem one22 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 22 23 := by
  apply Between.one
  have shape : pieces1[22]! = (⟨7369543006,7657280820,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
theorem one23 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 23 24 := by
  apply Between.one
  have shape : pieces1[23]! = (⟨7657280820,7952116492,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
theorem one24 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 24 25 := by
  apply Between.one
  have shape : pieces1[24]! = (⟨7952116492,8254225113,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 13 25 := (Between.join (Between.join (Between.join one13 (Between.join one14 one15)) (Between.join one16 (Between.join one17 one18))) (Between.join (Between.join one19 (Between.join one20 one21)) (Between.join one22 (Between.join one23 one24))))
#print axioms interval
end ProfileG1R13N12

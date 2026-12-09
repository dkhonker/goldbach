module

import all Init.Data.Array.Basic
public import SideProfile.ProfileG3R23N12BatchPiece11

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R23N12
set_option maxRecDepth 65536
theorem one23 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 23 24 := by
  apply Between.one
  have shape : pieces3[23]! = (⟨924480682,956375216,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
theorem one24 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 24 25 := by
  apply Between.one
  have shape : pieces3[24]! = (⟨956375216,988464649,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem one25 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 25 26 := by
  apply Between.one
  have shape : pieces3[25]! = (⟨988464649,1020750171,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 26 27 := by
  apply Between.one
  have shape : pieces3[26]! = (⟨1020750171,1053232982,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
theorem one27 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 27 28 := by
  apply Between.one
  have shape : pieces3[27]! = (⟨1053232982,1118795294,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem one28 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 28 29 := by
  apply Between.one
  have shape : pieces3[28]! = (⟨1118795294,1185161320,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 29 30 := by
  apply Between.one
  have shape : pieces3[29]! = (⟨1185161320,1320344039,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
theorem one30 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 30 31 := by
  apply Between.one
  have shape : pieces3[30]! = (⟨1320344039,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 31 32 := by
  apply Between.one
  have shape : pieces3[31]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
theorem one32 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 32 33 := by
  apply Between.one
  have shape : pieces3[32]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 33 34 := by
  apply Between.one
  have shape : pieces3[33]! = (⟨2047953458,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
theorem one34 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 34 35 := by
  apply Between.one
  have shape : pieces3[34]! = (⟨3413250864,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 23 35 := (Between.join (Between.join (Between.join one23 (Between.join one24 one25)) (Between.join one26 (Between.join one27 one28))) (Between.join (Between.join one29 (Between.join one30 one31)) (Between.join one32 (Between.join one33 one34))))
#print axioms interval
end ProfileG3R23N12

module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R16N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R16N12
set_option maxRecDepth 65536
theorem one16 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 16 17 := by
  apply Between.one
  have shape : pieces0[16]! = (⟨557499768508,615017783305,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
theorem one17 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 17 18 := by
  apply Between.one
  have shape : pieces0[17]! = (⟨615017783305,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
theorem one18 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 18 19 := by
  apply Between.one
  have shape : pieces0[18]! = (⟨678424642934,825378286095,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
theorem one19 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 19 20 := by
  apply Between.one
  have shape : pieces0[19]! = (⟨825378286095,1003963323632,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
theorem one20 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 20 21 := by
  apply Between.one
  have shape : pieces0[20]! = (⟨1003963323632,1220988331965,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
theorem one21 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 21 22 := by
  apply Between.one
  have shape : pieces0[21]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
theorem one22 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 22 23 := by
  apply Between.one
  have shape : pieces0[22]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
theorem one23 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 23 24 := by
  apply Between.one
  have shape : pieces0[23]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
theorem one24 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 24 25 := by
  apply Between.one
  have shape : pieces0[24]! = (⟨2194732482556,2668067494945,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem one25 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 25 26 := by
  apply Between.one
  have shape : pieces0[25]! = (⟨2668067494945,3243286653424,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 26 27 := by
  apply Between.one
  have shape : pieces0[26]! = (⟨3243286653424,3942320258841,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
theorem one27 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 27 28 := by
  apply Between.one
  have shape : pieces0[27]! = (⟨3942320258841,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 16 28 := (Between.join (Between.join (Between.join one16 (Between.join one17 one18)) (Between.join one19 (Between.join one20 one21))) (Between.join (Between.join one22 (Between.join one23 one24)) (Between.join one25 (Between.join one26 one27))))
#print axioms interval
end ProfileG0R16N12

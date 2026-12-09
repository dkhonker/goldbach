module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R25N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R25N12
set_option maxRecDepth 65536
theorem one25 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 25 26 := by
  apply Between.one
  have shape : pieces1[25]! = (⟨8254225113,8880983251,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 26 27 := by
  apply Between.one
  have shape : pieces1[26]! = (⟨8880983251,9539044263,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
theorem one27 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 27 28 := by
  apply Between.one
  have shape : pieces1[27]! = (⟨9539044263,10229971539,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem one28 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 28 29 := by
  apply Between.one
  have shape : pieces1[28]! = (⟨10229971539,10955406558,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 29 30 := by
  apply Between.one
  have shape : pieces1[29]! = (⟨10955406558,12516779731,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
theorem one30 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 30 31 := by
  apply Between.one
  have shape : pieces1[30]! = (⟨12516779731,14238010374,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 31 32 := by
  apply Between.one
  have shape : pieces1[31]! = (⟨14238010374,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
theorem one32 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 32 33 := by
  apply Between.one
  have shape : pieces1[32]! = (⟨16135465114,20533063233,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 33 34 := by
  apply Between.one
  have shape : pieces1[33]! = (⟨20533063233,25877233056,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
theorem one34 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 34 35 := by
  apply Between.one
  have shape : pieces1[34]! = (⟨25877233056,32371721712,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
theorem one35 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 35 36 := by
  apply Between.one
  have shape : pieces1[35]! = (⟨32371721712,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
theorem one36 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 36 37 := by
  apply Between.one
  have shape : pieces1[36]! = (⟨40264132377,49855364172,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 25 37 := (Between.join (Between.join (Between.join one25 (Between.join one26 one27)) (Between.join one28 (Between.join one29 one30))) (Between.join (Between.join one31 (Between.join one32 one33)) (Between.join one34 (Between.join one35 one36))))
#print axioms interval
end ProfileG1R25N12

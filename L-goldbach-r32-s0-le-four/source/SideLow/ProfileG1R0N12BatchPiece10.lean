module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R0N12BatchPiece09

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R0N12
set_option maxRecDepth 65536
theorem one0 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 0 1 := by
  apply Between.one
  have shape : pieces1[0]! = (⟨0,214508281,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
theorem one1 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 1 2 := by
  apply Between.one
  have shape : pieces1[1]! = (⟨214508281,439729987,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
theorem one2 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 2 3 := by
  apply Between.one
  have shape : pieces1[2]! = (⟨439729987,556524554,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
theorem one3 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 3 4 := by
  apply Between.one
  have shape : pieces1[3]! = (⟨556524554,676200188,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
theorem one4 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 4 5 := by
  apply Between.one
  have shape : pieces1[4]! = (⟨676200188,924480682,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
theorem one5 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 5 6 := by
  apply Between.one
  have shape : pieces1[5]! = (⟨924480682,1185161320,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
theorem one6 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 6 7 := by
  apply Between.one
  have shape : pieces1[6]! = (⟨1185161320,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
theorem one7 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 7 8 := by
  apply Between.one
  have shape : pieces1[7]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
theorem one8 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 8 9 := by
  apply Between.one
  have shape : pieces1[8]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
theorem one9 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 9 10 := by
  apply Between.one
  have shape : pieces1[9]! = (⟨2047953458,2364744935,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
theorem one10 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 10 11 := by
  apply Between.one
  have shape : pieces1[10]! = (⟨2364744935,2697358278,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
theorem one11 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 11 12 := by
  apply Between.one
  have shape : pieces1[11]! = (⟨2697358278,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 0 12 := (Between.join (Between.join (Between.join one0 (Between.join one1 one2)) (Between.join one3 (Between.join one4 one5))) (Between.join (Between.join one6 (Between.join one7 one8)) (Between.join one9 (Between.join one10 one11))))
#print axioms interval
end ProfileG1R0N12

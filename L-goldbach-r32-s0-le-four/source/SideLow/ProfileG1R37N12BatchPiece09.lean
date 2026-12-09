module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R37N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R37N12
set_option maxRecDepth 65536
theorem one37 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 37 38 := by
  apply Between.one
  have shape : pieces1[37]! = (⟨49855364172,61511083986,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
theorem one38 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 38 39 := by
  apply Between.one
  have shape : pieces1[38]! = (⟨61511083986,75675667562,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
theorem one39 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 39 40 := by
  apply Between.one
  have shape : pieces1[39]! = (⟨75675667562,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
theorem one40 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 40 41 := by
  apply Between.one
  have shape : pieces1[40]! = (⟨92889141385,113807771249,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
theorem one41 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 41 42 := by
  apply Between.one
  have shape : pieces1[41]! = (⟨113807771249,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
theorem one42 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 42 43 := by
  apply Between.one
  have shape : pieces1[42]! = (⟨139229082483,170122265687,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 43 44 := by
  apply Between.one
  have shape : pieces1[43]! = (⟨170122265687,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
theorem one44 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 44 45 := by
  apply Between.one
  have shape : pieces1[44]! = (⟨207665127256,253288993382,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 45 46 := by
  apply Between.one
  have shape : pieces1[45]! = (⟨253288993382,308733279550,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
theorem one46 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 46 47 := by
  apply Between.one
  have shape : pieces1[46]! = (⟨308733279550,376111805957,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
theorem one47 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 47 48 := by
  apply Between.one
  have shape : pieces1[47]! = (⟨376111805957,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
theorem one48 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 48 49 := by
  apply Between.one
  have shape : pieces1[48]! = (⟨457993387174,557499768508,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 37 49 := (Between.join (Between.join (Between.join one37 (Between.join one38 one39)) (Between.join one40 (Between.join one41 one42))) (Between.join (Between.join one43 (Between.join one44 one45)) (Between.join one46 (Between.join one47 one48))))
#print axioms interval
end ProfileG1R37N12

module

import all Init.Data.Array.Basic
public import SideProfile.ProfileG3R35N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R35N12
set_option maxRecDepth 65536
theorem one35 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 35 36 := by
  apply Between.one
  have shape : pieces3[35]! = (⟨5072425032,9539044263,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
theorem one36 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 36 37 := by
  apply Between.one
  have shape : pieces3[36]! = (⟨9539044263,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
theorem one37 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 37 38 := by
  apply Between.one
  have shape : pieces3[37]! = (⟨16135465114,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
theorem one38 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 38 39 := by
  apply Between.one
  have shape : pieces3[38]! = (⟨40264132377,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
theorem one39 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 39 40 := by
  apply Between.one
  have shape : pieces3[39]! = (⟨92889141385,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
theorem one40 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 40 41 := by
  apply Between.one
  have shape : pieces3[40]! = (⟨207665127256,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
theorem one41 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 41 42 := by
  apply Between.one
  have shape : pieces3[41]! = (⟨457993387174,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
theorem one42 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 42 43 := by
  apply Between.one
  have shape : pieces3[42]! = (⟨1003963323632,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 43 44 := by
  apply Between.one
  have shape : pieces3[43]! = (⟨2194732482556,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
theorem one44 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 44 45 := by
  apply Between.one
  have shape : pieces3[44]! = (⟨4791819052997,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 45 46 := by
  apply Between.one
  have shape : pieces3[45]! = (⟨10456106378402,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
theorem one46 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 46 47 := by
  apply Between.one
  have shape : pieces3[46]! = (⟨22810007580578,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 35 47 := (Between.join (Between.join (Between.join one35 (Between.join one36 one37)) (Between.join one38 (Between.join one39 one40))) (Between.join (Between.join one41 (Between.join one42 one43)) (Between.join one44 (Between.join one45 one46))))
#print axioms interval
end ProfileG3R35N12

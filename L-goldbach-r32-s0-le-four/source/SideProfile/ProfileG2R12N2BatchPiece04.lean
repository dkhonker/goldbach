module

import all Init.Data.Array.Basic
public import SideProfile.ProfileG2R12N2BatchPiece03

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG2R12N2
set_option maxRecDepth 65536
theorem one12 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 12 13 := by
  apply Between.one
  have shape : pieces2[12]! = (⟨236687793974573,516224934614696,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
theorem one13 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 13 14 := by
  apply Between.one
  have shape : pieces2[13]! = (⟨516224934614696,1125899906842624,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 12 14 := (Between.join one12 one13)
#print axioms interval
end ProfileG2R12N2

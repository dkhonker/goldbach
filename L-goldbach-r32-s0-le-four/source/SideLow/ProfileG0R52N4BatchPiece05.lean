module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R52N4BatchPiece04

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R52N4
set_option maxRecDepth 65536
theorem one52 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 52 53 := by
  apply Between.one
  have shape : pieces0[52]! = (⟨516224934614696,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
theorem one53 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 53 54 := by
  apply Between.one
  have shape : pieces0[53]! = (⟨627341950819648,762376619460303,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
theorem one54 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 54 55 := by
  apply Between.one
  have shape : pieces0[54]! = (⟨762376619460303,926477153812830,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
theorem one55 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 55 56 := by
  apply Between.one
  have shape : pieces0[55]! = (⟨926477153812830,1125899906842624,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row55
  norm_num [Piece.Price,point,v55,args55,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 52 56 := (Between.join (Between.join one52 one53) (Between.join one54 one55))
#print axioms interval
end ProfileG0R52N4

module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R61N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R61N12
set_option maxRecDepth 65536
theorem one61 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 61 62 := by
  apply Between.one
  have shape : pieces1[61]! = (⟨5824170281433,7078732461141,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row61
  norm_num [Piece.Price,point,v61,args61,val,scale] at h ⊢ <;> exact h
theorem one62 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 62 63 := by
  apply Between.one
  have shape : pieces1[62]! = (⟨7078732461141,8603335928835,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row62
  norm_num [Piece.Price,point,v62,args62,val,scale] at h ⊢ <;> exact h
theorem one63 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 63 64 := by
  apply Between.one
  have shape : pieces1[63]! = (⟨8603335928835,10456106378402,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row63
  norm_num [Piece.Price,point,v63,args63,val,scale] at h ⊢ <;> exact h
theorem one64 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 64 65 := by
  apply Between.one
  have shape : pieces1[64]! = (⟨10456106378402,12707680910090,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row64
  norm_num [Piece.Price,point,v64,args64,val,scale] at h ⊢ <;> exact h
theorem one65 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 65 66 := by
  apply Between.one
  have shape : pieces1[65]! = (⟨12707680910090,15443901078616,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row65
  norm_num [Piece.Price,point,v65,args65,val,scale] at h ⊢ <;> exact h
theorem one66 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 66 67 := by
  apply Between.one
  have shape : pieces1[66]! = (⟨15443901078616,18769085612938,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row66
  norm_num [Piece.Price,point,v66,args66,val,scale] at h ⊢ <;> exact h
theorem one67 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 67 68 := by
  apply Between.one
  have shape : pieces1[67]! = (⟨18769085612938,22810007580578,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row67
  norm_num [Piece.Price,point,v67,args67,val,scale] at h ⊢ <;> exact h
theorem one68 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 68 69 := by
  apply Between.one
  have shape : pieces1[68]! = (⟨22810007580578,27720727626340,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row68
  norm_num [Piece.Price,point,v68,args68,val,scale] at h ⊢ <;> exact h
theorem one69 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 69 70 := by
  apply Between.one
  have shape : pieces1[69]! = (⟨27720727626340,33688467553261,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row69
  norm_num [Piece.Price,point,v69,args69,val,scale] at h ⊢ <;> exact h
theorem one70 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 70 71 := by
  apply Between.one
  have shape : pieces1[70]! = (⟨33688467553261,40940748176770,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row70
  norm_num [Piece.Price,point,v70,args70,val,scale] at h ⊢ <;> exact h
theorem one71 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 71 72 := by
  apply Between.one
  have shape : pieces1[71]! = (⟨40940748176770,49754063583642,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row71
  norm_num [Piece.Price,point,v71,args71,val,scale] at h ⊢ <;> exact h
theorem one72 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 72 73 := by
  apply Between.one
  have shape : pieces1[72]! = (⟨49754063583642,60464422502902,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row72
  norm_num [Piece.Price,point,v72,args72,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 61 73 := (Between.join (Between.join (Between.join one61 (Between.join one62 one63)) (Between.join one64 (Between.join one65 one66))) (Between.join (Between.join one67 (Between.join one68 one69)) (Between.join one70 (Between.join one71 one72))))
#print axioms interval
end ProfileG1R61N12

module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R28N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R28N12
set_option maxRecDepth 65536
theorem one28 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 28 29 := by
  apply Between.one
  have shape : pieces0[28]! = (⟨4791819052997,5824170281433,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 29 30 := by
  apply Between.one
  have shape : pieces0[29]! = (⟨5824170281433,7078732461141,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
theorem one30 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 30 31 := by
  apply Between.one
  have shape : pieces0[30]! = (⟨7078732461141,8603335928835,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 31 32 := by
  apply Between.one
  have shape : pieces0[31]! = (⟨8603335928835,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
theorem one32 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 32 33 := by
  apply Between.one
  have shape : pieces0[32]! = (⟨10456106378402,12707680910090,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 33 34 := by
  apply Between.one
  have shape : pieces0[33]! = (⟨12707680910090,15443901078616,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
theorem one34 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 34 35 := by
  apply Between.one
  have shape : pieces0[34]! = (⟨15443901078616,18769085612938,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
theorem one35 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 35 36 := by
  apply Between.one
  have shape : pieces0[35]! = (⟨18769085612938,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
theorem one36 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 36 37 := by
  apply Between.one
  have shape : pieces0[36]! = (⟨22810007580578,27720727626340,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
theorem one37 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 37 38 := by
  apply Between.one
  have shape : pieces0[37]! = (⟨27720727626340,33688467553261,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
theorem one38 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 38 39 := by
  apply Between.one
  have shape : pieces0[38]! = (⟨33688467553261,40940748176770,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
theorem one39 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 39 40 := by
  apply Between.one
  have shape : pieces0[39]! = (⟨40940748176770,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 28 40 := (Between.join (Between.join (Between.join one28 (Between.join one29 one30)) (Between.join one31 (Between.join one32 one33))) (Between.join (Between.join one34 (Between.join one35 one36)) (Between.join one37 (Between.join one38 one39))))
#print axioms interval
end ProfileG0R28N12

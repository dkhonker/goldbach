module

import all Init.Data.Array.Basic
public import SideLow.ProfileG0R40N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R40N12
set_option maxRecDepth 65536
theorem one40 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 40 41 := by
  apply Between.one
  have shape : pieces0[40]! = (⟨49754063583642,60464422502902,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
theorem one41 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 41 42 := by
  apply Between.one
  have shape : pieces0[41]! = (⟨60464422502902,73480158679773,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
theorem one42 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 42 43 := by
  apply Between.one
  have shape : pieces0[42]! = (⟨73480158679773,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 43 44 := by
  apply Between.one
  have shape : pieces0[43]! = (⟨89297498649703,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
theorem one44 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 44 45 := by
  apply Between.one
  have shape : pieces0[44]! = (⟨108519480435792,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 45 46 := by
  apply Between.one
  have shape : pieces0[45]! = (⟨131878944447258,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
theorem one46 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 46 47 := by
  apply Between.one
  have shape : pieces0[46]! = (⟨160266473109777,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
theorem one47 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 47 48 := by
  apply Between.one
  have shape : pieces0[47]! = (⟨194764344429502,236687793974573,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
theorem one48 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 48 49 := by
  apply Between.one
  have shape : pieces0[48]! = (⟨236687793974573,287635158392186,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
theorem one49 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 49 50 := by
  apply Between.one
  have shape : pieces0[49]! = (⟨287635158392186,349548812188989,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
theorem one50 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 50 51 := by
  apply Between.one
  have shape : pieces0[50]! = (⟨349548812188989,424789220996966,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
theorem one51 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 51 52 := by
  apply Between.one
  have shape : pieces0[51]! = (⟨424789220996966,516224934614696,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row51
  norm_num [Piece.Price,point,v51,args51,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 40 52 := (Between.join (Between.join (Between.join one40 (Between.join one41 one42)) (Between.join one43 (Between.join one44 one45))) (Between.join (Between.join one46 (Between.join one47 one48)) (Between.join one49 (Between.join one50 one51))))
#print axioms interval
end ProfileG0R40N12

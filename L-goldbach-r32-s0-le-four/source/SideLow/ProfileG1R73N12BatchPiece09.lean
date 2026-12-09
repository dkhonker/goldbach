module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R73N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R73N12
set_option maxRecDepth 65536
theorem one73 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 73 74 := by
  apply Between.one
  have shape : pieces1[73]! = (⟨60464422502902,73480158679773,8,8,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row73
  norm_num [Piece.Price,point,v73,args73,val,scale] at h ⊢ <;> exact h
theorem one74 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 74 75 := by
  apply Between.one
  have shape : pieces1[74]! = (⟨73480158679773,81003689291346,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row74
  norm_num [Piece.Price,point,v74,args74,val,scale] at h ⊢ <;> exact h
theorem one75 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 75 76 := by
  apply Between.one
  have shape : pieces1[75]! = (⟨81003689291346,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row75
  norm_num [Piece.Price,point,v75,args75,val,scale] at h ⊢ <;> exact h
theorem one76 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 76 77 := by
  apply Between.one
  have shape : pieces1[76]! = (⟨89297498649703,98440449908111,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row76
  norm_num [Piece.Price,point,v76,args76,val,scale] at h ⊢ <;> exact h
theorem one77 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 77 78 := by
  apply Between.one
  have shape : pieces1[77]! = (⟨98440449908111,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row77
  norm_num [Piece.Price,point,v77,args77,val,scale] at h ⊢ <;> exact h
theorem one78 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 78 79 := by
  apply Between.one
  have shape : pieces1[78]! = (⟨108519480435792,119630428477265,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row78
  norm_num [Piece.Price,point,v78,args78,val,scale] at h ⊢ <;> exact h
theorem one79 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 79 80 := by
  apply Between.one
  have shape : pieces1[79]! = (⟨119630428477265,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row79
  norm_num [Piece.Price,point,v79,args79,val,scale] at h ⊢ <;> exact h
theorem one80 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 80 81 := by
  apply Between.one
  have shape : pieces1[80]! = (⟨131878944447258,145381495526352,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row80
  norm_num [Piece.Price,point,v80,args80,val,scale] at h ⊢ <;> exact h
theorem one81 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 81 82 := by
  apply Between.one
  have shape : pieces1[81]! = (⟨145381495526352,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row81
  norm_num [Piece.Price,point,v81,args81,val,scale] at h ⊢ <;> exact h
theorem one82 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 82 83 := by
  apply Between.one
  have shape : pieces1[82]! = (⟨160266473109777,176675413639695,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row82
  norm_num [Piece.Price,point,v82,args82,val,scale] at h ⊢ <;> exact h
theorem one83 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 83 84 := by
  apply Between.one
  have shape : pieces1[83]! = (⟨176675413639695,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row83
  norm_num [Piece.Price,point,v83,args83,val,scale] at h ⊢ <;> exact h
theorem one84 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 84 85 := by
  apply Between.one
  have shape : pieces1[84]! = (⟨194764344429502,214705267277131,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row84
  norm_num [Piece.Price,point,v84,args84,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 73 85 := (Between.join (Between.join (Between.join one73 (Between.join one74 one75)) (Between.join one76 (Between.join one77 one78))) (Between.join (Between.join one79 (Between.join one80 one81)) (Between.join one82 (Between.join one83 one84))))
#print axioms interval
end ProfileG1R73N12

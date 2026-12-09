module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R85N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R85N12
set_option maxRecDepth 65536
theorem one85 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 85 86 := by
  apply Between.one
  have shape : pieces1[85]! = (⟨214705267277131,236687793974573,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row85
  norm_num [Piece.Price,point,v85,args85,val,scale] at h ⊢ <;> exact h
theorem one86 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 86 87 := by
  apply Between.one
  have shape : pieces1[86]! = (⟨236687793974573,260920949265133,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row86
  norm_num [Piece.Price,point,v86,args86,val,scale] at h ⊢ <;> exact h
theorem one87 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 87 88 := by
  apply Between.one
  have shape : pieces1[87]! = (⟨260920949265133,287635158392186,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row87
  norm_num [Piece.Price,point,v87,args87,val,scale] at h ⊢ <;> exact h
theorem one88 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 88 89 := by
  apply Between.one
  have shape : pieces1[88]! = (⟨287635158392186,317084438138347,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row88
  norm_num [Piece.Price,point,v88,args88,val,scale] at h ⊢ <;> exact h
theorem one89 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 89 90 := by
  apply Between.one
  have shape : pieces1[89]! = (⟨317084438138347,349548812188989,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row89
  norm_num [Piece.Price,point,v89,args89,val,scale] at h ⊢ <;> exact h
theorem one90 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 90 91 := by
  apply Between.one
  have shape : pieces1[90]! = (⟨349548812188989,385336973786974,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row90
  norm_num [Piece.Price,point,v90,args90,val,scale] at h ⊢ <;> exact h
theorem one91 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 91 92 := by
  apply Between.one
  have shape : pieces1[91]! = (⟨385336973786974,424789220996966,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row91
  norm_num [Piece.Price,point,v91,args91,val,scale] at h ⊢ <;> exact h
theorem one92 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 92 93 := by
  apply Between.one
  have shape : pieces1[92]! = (⟨424789220996966,468280692489761,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row92
  norm_num [Piece.Price,point,v92,args92,val,scale] at h ⊢ <;> exact h
theorem one93 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 93 94 := by
  apply Between.one
  have shape : pieces1[93]! = (⟨468280692489761,516224934614696,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row93
  norm_num [Piece.Price,point,v93,args93,val,scale] at h ⊢ <;> exact h
theorem one94 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 94 95 := by
  apply Between.one
  have shape : pieces1[94]! = (⟨516224934614696,569077833678252,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row94
  norm_num [Piece.Price,point,v94,args94,val,scale] at h ⊢ <;> exact h
theorem one95 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 95 96 := by
  apply Between.one
  have shape : pieces1[95]! = (⟨569077833678252,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row95
  norm_num [Piece.Price,point,v95,args95,val,scale] at h ⊢ <;> exact h
theorem one96 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 96 97 := by
  apply Between.one
  have shape : pieces1[96]! = (⟨627341950819648,691571300702310,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row96
  norm_num [Piece.Price,point,v96,args96,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 85 97 := (Between.join (Between.join (Between.join one85 (Between.join one86 one87)) (Between.join one88 (Between.join one89 one90))) (Between.join (Between.join one91 (Between.join one92 one93)) (Between.join one94 (Between.join one95 one96))))
#print axioms interval
end ProfileG1R85N12

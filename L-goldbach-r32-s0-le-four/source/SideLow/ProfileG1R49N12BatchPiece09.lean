module

import all Init.Data.Array.Basic
public import SideLow.ProfileG1R49N12BatchPiece08

@[expose] public section

open ScaledGrid
open ScaledGrid ExpLookup
open ScaledGrid GoldbachEnergy
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R49N12
set_option maxRecDepth 65536
theorem one49 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 49 50 := by
  apply Between.one
  have shape : pieces1[49]! = (⟨557499768508,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
theorem one50 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 50 51 := by
  apply Between.one
  have shape : pieces1[50]! = (⟨678424642934,825378286095,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
theorem one51 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 51 52 := by
  apply Between.one
  have shape : pieces1[51]! = (⟨825378286095,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row51
  norm_num [Piece.Price,point,v51,args51,val,scale] at h ⊢ <;> exact h
theorem one52 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 52 53 := by
  apply Between.one
  have shape : pieces1[52]! = (⟨1003963323632,1220988331965,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
theorem one53 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 53 54 := by
  apply Between.one
  have shape : pieces1[53]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
theorem one54 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 54 55 := by
  apply Between.one
  have shape : pieces1[54]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
theorem one55 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 55 56 := by
  apply Between.one
  have shape : pieces1[55]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row55
  norm_num [Piece.Price,point,v55,args55,val,scale] at h ⊢ <;> exact h
theorem one56 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 56 57 := by
  apply Between.one
  have shape : pieces1[56]! = (⟨2194732482556,2668067494945,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row56
  norm_num [Piece.Price,point,v56,args56,val,scale] at h ⊢ <;> exact h
theorem one57 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 57 58 := by
  apply Between.one
  have shape : pieces1[57]! = (⟨2668067494945,3243286653424,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row57
  norm_num [Piece.Price,point,v57,args57,val,scale] at h ⊢ <;> exact h
theorem one58 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 58 59 := by
  apply Between.one
  have shape : pieces1[58]! = (⟨3243286653424,3942320258841,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row58
  norm_num [Piece.Price,point,v58,args58,val,scale] at h ⊢ <;> exact h
theorem one59 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 59 60 := by
  apply Between.one
  have shape : pieces1[59]! = (⟨3942320258841,4791819052997,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row59
  norm_num [Piece.Price,point,v59,args59,val,scale] at h ⊢ <;> exact h
theorem one60 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 60 61 := by
  apply Between.one
  have shape : pieces1[60]! = (⟨4791819052997,5824170281433,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row60
  norm_num [Piece.Price,point,v60,args60,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 49 61 := (Between.join (Between.join (Between.join one49 (Between.join one50 one51)) (Between.join one52 (Between.join one53 one54))) (Between.join (Between.join one55 (Between.join one56 one57)) (Between.join one58 (Between.join one59 one60))))
#print axioms interval
end ProfileG1R49N12

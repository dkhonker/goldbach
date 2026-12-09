import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FourierUnitPhase
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

noncomputable def unitMode (ν : ℝ) (z : ℤ) : ℂ :=
  circleMap 0 1 (2*Real.pi*(ν*(z:ℝ)))

theorem unitMode_norm (ν : ℝ) (z : ℤ) : ‖unitMode ν z‖=1 := by
  rw [unitMode,norm_circleMap_zero,abs_one]

theorem unitMode_add (ν : ℝ) (a b : ℤ) :
    unitMode ν (a+b) = unitMode ν a * unitMode ν b := by
  unfold unitMode
  rw [circleMap_zero_mul,one_mul]
  congr 1
  push_cast
  ring

/-- One phase chosen from the large Fourier coefficient works for *all*
translates, on any ambient finite support containing that translate. -/
theorem large_mode_gives_shifted_phase
    (Y : Finset ℤ) (p : ℤ→ℝ) (ν eps : ℝ) (heps : eps^2<1)
    (hp1 : ∑ i∈Y, p i=1)
    (hlarge : 1-eps^2≤‖∑ i∈Y, (p i:ℂ)*unitMode ν i‖) :
    ∃ v : ℂ, ‖v‖=1 ∧ ∀ (a : ℤ) (J : Finset ℤ),
      Y.image (fun y => y+a) ⊆ J →
      ∑ z∈J, (if z-a∈Y then p (z-a) else 0) *
        dist (unitMode ν z) (unitMode ν a*v)^2 ≤ 2*eps^2 := by
  obtain ⟨v,hv,hvbound⟩ := large_mean_near_unit_phase Y p (unitMode ν) (eps^2) heps hp1
    (fun i _ => unitMode_norm ν i) hlarge
  refine ⟨v,hv,?_⟩
  intro a J hJ
  let s := fun z : ℤ => (if z-a∈Y then p (z-a) else 0) *
      dist (unitMode ν z) (unitMode ν a*v)^2
  have hEq : (∑ z∈J, s z) = ∑ z∈Y.image (fun y => y+a), s z := by
    symm
    refine Finset.sum_subset hJ (fun z _ hnot => ?_)
    have hz : z-a∉Y := fun hh => hnot (Finset.mem_image.mpr ⟨z-a,hh,by omega⟩)
    simp [s,hz]
  change ∑ z∈J, s z ≤ _
  rw [hEq,Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
  have hEq2 (y : ℤ) (hy : y∈Y) :
      s (y+a)=p y*‖unitMode ν y-v‖^2 := by
    dsimp [s]
    simp only [add_sub_cancel_right,if_pos hy,dist_eq_norm]
    rw [unitMode_add, mul_comm (unitMode ν y) (unitMode ν a), ← mul_sub,
      norm_mul,unitMode_norm,one_mul]
  exact (Finset.sum_congr rfl hEq2).trans_le hvbound

end GoldbachWork

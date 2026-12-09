import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

noncomputable def extend_integer_phase {ι : Type} [Fintype ι]
    (f : (ι → ℤ) →+ ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact {
    toFun := fun x => ∑ i, x i * f (Pi.single i 1)
    map_add' := by
      intro x y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }

/-- Every real-valued phase homomorphism of a finite free integer lattice
extends to a real linear form, with the same values at integer points. -/
theorem extend_integer_phase_agrees {ι : Type} [Fintype ι] (f : (ι → ℤ) →+ ℝ)
    (x : ι → ℤ) :
    extend_integer_phase f (fun i => (x i:ℝ)) = f x := by
  classical
  have hx : (∑ i, x i • Pi.single i (1:ℤ))=x := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb, Ne.symm hb]
    · simp
  change (∑ i, (x i:ℝ)*f (Pi.single i 1))=f x
  conv_rhs => rw [← hx]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul]

end GoldbachWork

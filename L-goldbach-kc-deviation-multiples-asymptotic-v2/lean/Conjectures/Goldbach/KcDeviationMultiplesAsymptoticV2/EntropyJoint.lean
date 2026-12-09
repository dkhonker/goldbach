import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
namespace GoldbachWork
open scoped BigOperators

/-- Multiplying the normalized row by its marginal recovers the joint
atom, even when the row marginal is zero. -/
theorem marginal_mul_conditional {ι κ : Type} (s : Finset κ) (p : ι→κ→ℝ)
    (i : ι) (j : κ) (hj : j∈s) (hp : ∀ k∈s, 0≤p i k) :
    jointMarginal s p i*jointConditional s p i j=p i j := by
  unfold jointConditional
  by_cases h0 : jointMarginal s p i=0
  · have hz : p i j=0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp h0 _ hj
    rw [h0,hz,zero_mul]
  · field_simp

/-- The entropy of a finite joint table is at most the sum of the
entropies of its two marginals, including zero rows and columns. -/
theorem joint_entropy_subadditivity {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (p : ι→κ→ℝ) (hp : ∀ i∈s, ∀ j∈t, 0≤p i j)
    (h1 : ∑ i∈s, ∑ j∈t, p i j=1) :
    (∑ i∈s,∑ j∈t, Real.negMulLog (p i j)) ≤
      finiteEntropy s (jointMarginal t p)+
        finiteEntropy t (fun j => ∑ i∈s, p i j) := by
  rw [finite_entropy_chain s t p hp]
  refine add_le_add (le_refl _) ?_
  have hw : ∀ i∈s, 0≤jointMarginal t p i := fun i hi => Finset.sum_nonneg (hp i hi)
  have hq : ∀ i∈s, ∀ j∈t, 0≤jointConditional t p i j :=
    fun i hi j hj => div_nonneg (hp i hi j hj) (hw i hi)
  have h := finite_entropy_mixture s t (jointMarginal t p) (jointConditional t p) hw h1 hq
  apply h.trans_eq
  unfold finiteEntropy
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact marginal_mul_conditional t p i j hj (hp i hi)

end GoldbachWork

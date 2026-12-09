import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
namespace GoldbachWork
open scoped BigOperators

/-- Grouping the value of a conditioning variable cannot make the average
conditional entropy smaller. This includes accidental zero-weight groups
and arbitrary finite supports of the original and grouped variable. -/
theorem finite_entropy_conditioning_partition
    {ι κ ω : Type} [DecidableEq ω]
    (s : Finset ι) (t : Finset κ) (u : Finset ω) (g : ι → ω)
    (hgu : ∀ i∈s, g i∈u) (w : ι → ℝ) (q : ι → κ → ℝ)
    (hw : ∀ i∈s, 0≤w i) (hq : ∀ i∈s, ∀ j∈t, 0≤q i j) :
    let b := fun a => s.filter (fun i => g i=a)
    let W := fun a => ∑ i∈b a, w i
    let row := fun a j => ∑ i∈b a, (w i/W a)*q i j
    ∑ i∈s, w i*finiteEntropy t (q i) ≤
      ∑ a∈u, W a*finiteEntropy t (row a) := by
  intro b W row
  calc
    _ = ∑ a∈u, ∑ i∈b a, w i*finiteEntropy t (q i) :=
      (Finset.sum_fiberwise_of_maps_to hgu _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      have hwi : ∀ i∈b a, 0≤w i := fun i hi => hw i (Finset.mem_filter.mp hi).1
      have hW : 0≤W a := Finset.sum_nonneg hwi
      by_cases h0 : W a=0
      · have hzero : ∀ i∈b a, w i=0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hwi).mp h0
        rw [h0, zero_mul, Finset.sum_eq_zero]
        exact fun i hi => by rw [hzero i hi, zero_mul]
      · have hsum : ∑ i∈b a, w i/W a=1 := by
          rw [← Finset.sum_div]
          exact div_self h0
        have hmix := finite_entropy_mixture (b a) t (fun i => w i/W a) q
          (fun i hi => div_nonneg (hwi i hi) hW) hsum
          (fun i hi j hj => hq i (Finset.mem_filter.mp hi).1 j hj)
        have h₁ : W a * (∑ i∈b a, (w i/W a)*finiteEntropy t (q i)) =
            ∑ i∈b a, w i*finiteEntropy t (q i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          field_simp
        rw [← h₁]
        exact mul_le_mul_of_nonneg_left hmix hW

end GoldbachWork

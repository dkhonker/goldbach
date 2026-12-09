import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawConditionalRows
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDifferenceKernel
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators

/-- Average increase of the distance to a fixed law, caused by
conditioning the first summand on a separate independent sum. The
information penalty is exactly half the entropy gained from the sum. -/
theorem conditional_penalty_rise (X Y U : IntegerLaw) :
    (∑ s∈(X.convolve Y).support, (X.convolve Y).mass s*(X.conditionalLaw Y s).distance U) ≤
      X.distance U + ((X.convolve Y).entropy-Y.entropy)/2 := by
  let S := (X.convolve Y).support
  let D := (X.convolve U.reflect).support
  let w := (X.convolve Y).mass
  let K (s : ℤ) := X.conditionalLaw Y s
  let q (s : ℤ) := ((K s).convolve U.reflect).mass
  have hDs (s : ℤ) : ((K s).convolve U.reflect).support=D := by
    dsimp [D]
    rw [convolve_support,convolve_support]
    rfl
  have hq0 (s : ℤ) (_ : s∈S) (z : ℤ) (hz : z∈D) : 0≤q s z :=
    ((K s).convolve U.reflect).nonneg z ((hDs s).symm ▸ hz)
  have hmix (z : ℤ) :
      ∑ s∈S, w s*q s z = (X.convolve U.reflect).mass z := by
    simp only [q,difference_mass_left]
    have hcard (s : ℤ) : (K s).support=X.support := rfl
    simp only [hcard,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    · congr 1
      exact conditionalLaw_mix_recovers X Y hx
  have h := finite_entropy_mixture S D w q (X.convolve Y).nonneg (X.convolve Y).total hq0
  have hE (s : ℤ) : finiteEntropy D (q s) = ((K s).convolve U.reflect).entropy := by
    unfold entropy finiteEntropy q
    rw [hDs]
  have hR : finiteEntropy D (fun z => ∑ s∈S, w s*q s z) = (X.convolve U.reflect).entropy := by
    unfold finiteEntropy entropy D
    simp only [hmix]
  rw [hR] at h
  simp only [hE] at h
  have hcond := conditionalLaw_entropy_mean X Y
  have hchain := condFirst_entropy_chain X Y
  have hweighted :
      (∑ s∈S, w s*(K s).distance U) =
      (∑ s∈S, w s*((K s).convolve U.reflect).entropy) -
        ((∑ s∈S, w s*(K s).entropy)+U.entropy)/2 := by
    simp only [distance,mul_sub,Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ s∈S, (w s*(K s).entropy+w s*U.entropy)/2 := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ s∈S, w s=1 from (X.convolve Y).total,one_mul]
  change (∑ s∈S, w s*(K s).distance U) ≤ _
  rw [hweighted,distance]
  change (∑ s∈S, w s*(K s).entropy) = conditionalSumEntropy X Y at hcond
  linarith only [h,hcond,hchain]

end IntegerLaw
end GoldbachWork

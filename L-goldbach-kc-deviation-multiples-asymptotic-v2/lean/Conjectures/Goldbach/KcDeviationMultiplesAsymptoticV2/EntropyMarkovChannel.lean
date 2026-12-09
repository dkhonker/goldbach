import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
open scoped BigOperators

/-- Conditional entropy cannot decrease when the conditioning variable
is passed through a stochastic channel independent of the sampled atom
given its original row. Handles zero output masses by the zero convention. -/
theorem finite_markov_channel_increases_conditional_entropy
    {ι κ ω : Type} (I : Finset ι) (J : Finset κ) (O : Finset ω)
    (p : ι→ℝ) (q : ι→κ→ℝ) (trans : ι→ω→ℝ)
    (hp : ∀ i∈I, 0≤p i)
    (hq : ∀ i∈I, ∀ j∈J, 0≤q i j)
    (ht : ∀ i∈I, ∀ z∈O, 0≤trans i z) (ht1 : ∀ i∈I, ∑ z∈O, trans i z=1) :
    let m := fun z => ∑ i∈I, p i*trans i z
    let row := fun z j => ∑ i∈I, ((p i*trans i z)/m z)*q i j
    (∑ i∈I, p i*finiteEntropy J (q i)) ≤
      ∑ z∈O, m z*finiteEntropy J (row z) := by
  intro m row
  have hlocal (z : ω) (hz : z∈O) :
      (∑ i∈I, (p i*trans i z)*finiteEntropy J (q i)) ≤
        m z*finiteEntropy J (row z) := by
    have hw : ∀ i∈I, 0≤p i*trans i z := fun i hi => mul_nonneg (hp i hi) (ht i hi z hz)
    have hm : 0≤m z := Finset.sum_nonneg hw
    by_cases hm0 : m z=0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hm0
      rw [hm0,zero_mul]
      exact le_of_eq (Finset.sum_eq_zero (fun i hi => by rw [hzero i hi,zero_mul]))
    · have hm1 : ∑ i∈I, (p i*trans i z)/m z=1 := by
        rw [← Finset.sum_div]
        exact div_self hm0
      have hh := finite_entropy_mixture I J (fun i => (p i*trans i z)/m z) q
        (fun i hi => div_nonneg (hw i hi) hm) hm1 hq
      have heq :
          m z * (∑ i∈I, ((p i*trans i z)/m z)*finiteEntropy J (q i)) =
            ∑ i∈I, (p i*trans i z)*finiteEntropy J (q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hh hm
  calc
    _ = ∑ i∈I, ∑ z∈O, (p i*trans i z)*finiteEntropy J (q i) := by
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs => rw [← one_mul (p i), ← ht1 i hi]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ z∈O, ∑ i∈I, (p i*trans i z)*finiteEntropy J (q i) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hlocal

end GoldbachWork

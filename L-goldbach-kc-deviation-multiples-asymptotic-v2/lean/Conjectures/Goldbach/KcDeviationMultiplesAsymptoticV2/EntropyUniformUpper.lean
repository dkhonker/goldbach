import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDistance
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators

/-- The entropy of X minus the uniform law on A is at most log |A|
plus their entropic distance, when X is supported on A. -/
theorem entropy_mixed_upper_from_uniform_distance
    (X : IntegerLaw) (A : Finset ℤ) (hA : A.Nonempty) (hXA : X.support⊆A) :
    (X.convolve (uniform A hA).reflect).entropy ≤
      Real.log (A.card:ℝ)+X.distance (uniform A hA) := by
  have hne : X.support.Nonempty := by
    by_contra! h
    have ht := X.total
    rw [h,Finset.sum_empty] at ht
    norm_num at ht
  have hX := entropy_le_log_card X.support hne X.mass X.nonneg X.total
  change X.entropy ≤ Real.log (X.support.card:ℝ) at hX
  have hcard : (X.support.card:ℝ)≤A.card := by exact_mod_cast Finset.card_le_card hXA
  have hnear := hX.trans (Real.log_le_log (Nat.cast_pos.mpr hne.card_pos) hcard)
  unfold distance
  rw [entropy_uniform]
  linarith only [hnear]

end IntegerLaw
end GoldbachWork

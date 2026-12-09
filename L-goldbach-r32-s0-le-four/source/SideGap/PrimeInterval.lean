module

public import SideGap.WeightedBound
public import SideGap.LocalLowZeros
public import SideGap.LeakOutside
public import SideTail.TernaryGoldbach.Statement

@[expose] public section


open scoped Real
namespace TernaryGoldbach.Explicit

/-- Every x in the analytic range admits a prime in the interval needed
for the binary-Goldbach transfer at 4·10^15. -/
theorem exists_prime_in_sqrt_interval (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 1e15 ≤ x) (hX : x ≤ 1e27) :
    ∃ p : ℕ, p.Prime ∧ x - 126.2 * √x < p ∧ (p : ℝ) ≤ x := by
  apply localized_prime_of_low_and_leak hx hX (rhBelow_of_full_rh hRH _)
  · intro T
    have h := localized_low_zeros_lt hRH hx hX T
    dsimp only at h
    rwa [show -(12.6/√x) - 101/√x = -(113.6/√x) by ring] at h
  · have hx' : 10^15 ≤ x := by norm_num at hx ⊢; exact hx
    have hX' : x ≤ 10^27 := by norm_num at hX ⊢; exact hX
    have h := GrhGoldbach.LocalLeak.gaussian_leak_difference_0511 hx' hX'
    dsimp only at h ⊢
    rw [show -(4.5*(2.8/√x)) - 101/√x = -(113.6/√x) by ring,
      show -(4.5*(2.8/√x)) = -(12.6/√x) by ring] at h
    exact h

#print axioms exists_prime_in_sqrt_interval

end TernaryGoldbach.Explicit

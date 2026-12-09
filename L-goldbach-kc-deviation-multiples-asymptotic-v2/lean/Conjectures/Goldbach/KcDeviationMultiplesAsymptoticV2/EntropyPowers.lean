import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDiminishing
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyUniformUpper
namespace GoldbachWork
namespace IntegerLaw
open scoped Pointwise

theorem convolve_power_add_entropy (X : IntegerLaw) (i j : ℕ) :
    ((X.power i).convolve (X.power j)).entropy=(X.power (i+j)).entropy := by
  apply entropy_of_same_fourier
  · induction j with
    | zero =>
        rw [convolve_support]
        change (X.power i).support + (0 : Finset ℤ) = (X.power i).support
        exact add_zero _
    | succ j ih =>
        simp only [power,convolve_support] at *
        rw [← add_assoc,ih]
        rfl
  · intro t
    simp only [convolve_fourier,power_fourier,pow_add]

/-- Entropy increments of the exact integer convolution powers are
nonincreasing. This supplies the smoothing-law gain estimate. -/
theorem entropy_power_increments_antitone (X : IntegerLaw) :
    Antitone (fun n => (X.power (n+2)).entropy-(X.power (n+1)).entropy) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := entropy_increment_diminishes X (X.power (n+1)) X
  rw [convolve_assoc_entropy X (X.power (n+1)) X] at h
  change (X.convolve (X.power (n+2))).entropy-(X.power (n+2)).entropy ≤
    (X.convolve (X.power (n+1))).entropy-(X.power (n+1)).entropy at h
  rwa [entropy_convolve_comm X (X.power (n+2)),entropy_convolve_comm X (X.power (n+1))] at h

/-- Adding a fixed independent law reduces the increment along a power
of X. For n≥1 this is exactly the step with the reflected uniform law in
the upper spectral mass argument. -/
theorem mixed_entropy_power_increment (X Z : IntegerLaw) (n : ℕ) (hn : 1≤n) :
    ((X.power n).convolve Z).entropy-(X.convolve Z).entropy ≤
      (X.power n).entropy-X.entropy := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n=j+1 := by omega
  rw [hn']
  exact entropy_increment_diminishes (X.power j) X Z

/-- The entropy of the smoothed power minus the uniform law is at most
log |A|, plus the initial uniform distance, plus entropy growth. -/
theorem power_entropy_mixed_upper (X : IntegerLaw) (A : Finset ℤ) (hA : A.Nonempty)
    (hXA : X.support⊆A) (n : ℕ) (hn : 1≤n) :
    ((X.power n).convolve (uniform A hA).reflect).entropy ≤
      Real.log (A.card:ℝ)+X.distance (uniform A hA)+((X.power n).entropy-X.entropy) := by
  have hp := mixed_entropy_power_increment X (uniform A hA).reflect n hn
  have hU := entropy_mixed_upper_from_uniform_distance X A hA hXA
  linarith only [hp,hU]

end IntegerLaw
end GoldbachWork

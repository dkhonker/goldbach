import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PropositionEighteen

/- The proof follows Karalis and Cleveland, Two-sided deviations in Goldbach’s formula on arithmetic progressions under GRH, version 5 (Zenodo 24943007). Selected analytic and weighted-inverse helpers are adapted from the publicly attributed source in Goldbach-Proofs/goldbach-proofs, commit 66883d24, under Apache-2.0. The cover, incidence, and final assembly are separately formalized. -/

theorem Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (γ δ : ℝ), 0 < γ → γ < 1/2 → 0 < δ → ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧ ∀ (M K : ℕ), 2 ≤ M → Even M → 2 ≤ K → Real.log (K : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * ((K * M : ℕ) : ℝ)))) ^ (2 + δ)) → ((Finset.Ico K (2 * K)).filter (fun k : ℕ => |R (k * M) - ((k * M : ℕ) : ℝ) * S (k * M)| > ((k * M : ℕ) : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ))).card < Real.sqrt (K : ℝ) * Real.exp (-c * Real.sqrt (Real.log (K : ℝ) * Real.log (Real.log (K : ℝ))))) := by
  letI : GoldbachWork.AnalyticInput :=
    ⟨LFunction_eq_zero_re, LFunction_ne_zero_of_half_lt_re⟩
  exact GoldbachWork.frozen_target_from_appC GoldbachWork.two_signed_appC_reference

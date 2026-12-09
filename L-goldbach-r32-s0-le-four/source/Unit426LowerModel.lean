module

public import SideTail.LowerModel
public import Unit426Coefficient
public import Unit426PrincipalMajor

public import UnitThreeRamanujan
public import Unit426Log
@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.LowerModel. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open MeasureTheory Real Finset TernaryGoldbach GoldbachEnergy

noncomputable section

namespace GoldbachRoute

theorem restricted_model_lower_from_two_e19_unit3_426 {N : ℕ} (ho : Odd N) (hn3 : ¬3∣N) (hn : 3169173924735215236 ≤ N) :
    0.3554*(N:ℝ)^2 < (restrictedModel N).re := by
  have hn' : (3169173924735215236:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0<(N:ℝ) := lt_of_lt_of_le (by norm_num) hn'
  have hL : 42.6≤Real.log N := unit426_log hn'
  have hQ : 400 ≤ ⌊modulusCutoff N⌋₊ := by
    apply Nat.le_floor
    unfold modulusCutoff
    nlinarith only [sq_nonneg (Real.log N-42.6),hL]
  let S := ∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, GoldbachSingular.fourierCoefficient N q
  have hS : 1.939 ≤ S.re := GoldbachSingular.truncated_ramanujan_lower_unit3 ho hn3 hQ
  have he : 0.3566 < S.re/(2*exp 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [exp_one_lt_d9]
  have herr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (restrictedModel_error_from_two_e19_unit3_426 hn))
  change -(0.00112*(N:ℝ)^2) ≤ (restrictedModel N-S*(((N:ℝ)^2/(2*exp 1):ℝ):ℂ)).re at herr
  rw [Complex.sub_re,Complex.mul_re] at herr
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at herr
  rw [show S.re*((N:ℝ)^2/(2*exp 1)) = (S.re/(2*exp 1))*(N:ℝ)^2 by ring] at herr
  linarith only [herr,mul_lt_mul_of_pos_right he (sq_pos_of_pos hp),sq_pos_of_pos hp]

theorem primes_from_two_e19_comparison_unit3_426 (rh : RiemannHypothesis) {N : ℕ} (ho : Odd N) (hn3 : ¬3∣N) (hn : 3169173924735215236 ≤ N)
    (htop : N≤10^20)
    (hmin : ∀ u ∈ minorArcs N, ‖wave N u‖ ≤ 0.69*N/Real.log N)
    (hmaj : (restrictedModel N).re - 0.0083*(N:ℝ)^2 ≤
      (∫ u in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N u).re) : IsSumOfThreePrimes N := by
  apply three_primes_from_bounded_arcs_unit3_426 rh (c:=0.69) (m:=0.3554-0.0083) (by norm_num)
    (by norm_num) N hn htop (measurable_minorArcs N) Set.sdiff_subset hmin
  linarith only [restricted_model_lower_from_two_e19_unit3_426 ho hn3 hn,hmaj]

end GoldbachRoute

module

public import SideTail.PrincipalMajor
public import Unit426PrincipalTail


@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.PrincipalMajor. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real MeasureTheory Finset ArithmeticFunction TernaryGoldbach Filter

open scoped ArithmeticFunction.Moebius

noncomputable section

namespace GoldbachEnergy

theorem restrictedModel_error_from_two_e19_unit3_426 {N : ℕ} (hN : (3169173924735215236) ≤ N) :
    ‖restrictedModel N - (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊,
      GoldbachSingular.fourierCoefficient N q) * (((N:ℝ)^2/(2*Real.exp 1):ℝ):ℂ)‖ ≤
      0.00112*(N:ℝ)^2 := by
  have hn : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hM (q : ℕ) : GoldbachSingular.fourierCoefficient N q * (((N:ℝ)^2/(2*Real.exp 1):ℝ):ℂ) =
      centrePhase N q * ∫ u, localCube N q u := by
    rw [localCube_full (show 0<(N:ℝ) by linarith)]
    change (ratAmplitude q * centrePhase N q) * _ = _
    ring
  unfold restrictedModel
  rw [sum_mul]
  simp_rw [hM]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_principal_tails_from_two_e19_unit3_426 (by exact_mod_cast hN))
  apply sum_le_sum
  intro q hq
  rw [norm_mul]
  exact mul_le_mul (norm_centrePhase N q) (localCube_window_error hn q (mem_Icc.mp hq).1)
    (norm_nonneg _) (by positivity)

end GoldbachEnergy

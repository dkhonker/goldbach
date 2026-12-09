module
public import RhMassAtZero
public import SideTail.TailCharacter
@[expose] public section
open Real Finset TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

private theorem fixed_gamma0 :
    gammaBudget 1 1 (tailTiling 1) ≤ 6000 := by
  have hp := product_log_BP (d:=1) (q:=1) (N:=(2:ℝ)^10) (Y:=8+‖(1:ℂ)‖)
    le_rfl (by positivity) (by norm_num)
  rw [Real.log_pow] at hp
  have hb : Real.log (BP 1 (8+‖(1:ℂ)‖)/0.355) ≤ 11*56 := by nlinarith only [hp,Real.log_two_lt_d9]
  have hh := tail_gamma (q:=1) (L:=56) le_rfl (1:ℂ) (by simp)
    (by simp; linarith [Real.pi_gt_three]) hb
  norm_num at hh
  linarith

/-- Uniform in the desired strip, including the N/2 first moment without
requiring log (N/2) ≥ 44. -/
theorem mass_budget_0_small {X : ℝ} (hlo : 10^18≤X) (hhi : X≤10^20) :
    charBudget 1 3 X 0 (tailTiling 1) (tailTiling 1) ≤ 0.001*X := by
  have X0 : 0<X := lt_of_lt_of_le (by norm_num) hlo
  have X1 : 1≤X := by linarith
  have z1 : twistRate 0=1 := by simp [twistRate]
  have hl2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hleft : leftCoeff 3 ≤ 1000 := by
    unfold leftCoeff
    have hu : 2/Real.log 2 ≤ 4 := by rw [div_le_iff₀ (by linarith)];linarith
    linarith
  have hrt : Real.sqrt (2*π) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hroot : 1≤Real.sqrt X := by simpa using Real.sqrt_le_sqrt X1
  have hfac : (Real.sqrt ‖(1:ℂ)‖+Real.sqrt X)*X^(-(1/2):ℝ) ≤ 2 := by
    rw [norm_one,Real.sqrt_one,Real.rpow_neg X0.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv,
        div_le_iff₀ (Real.sqrt_pos.mpr X0)]
    linarith
  have hgap : 2/gapAngle (1:ℂ) ≤ 2 := by
    simp only [gapAngle,Complex.arg_one,abs_zero,sub_zero]
    rw [div_le_iff₀ (by positivity)];linarith [Real.pi_gt_three]
  have hcont : contourBudget 3 X 0 / (2*π) ≤ 12000 := by
    have hh := mul_le_mul hleft hrt (Real.sqrt_nonneg _) (by norm_num)
    have hhh := mul_le_mul hh hfac
      (show 0≤(Real.sqrt ‖(1:ℂ)‖+Real.sqrt X)*X^(-(1/2):ℝ) by positivity) (by norm_num)
    have hg0 : 0≤2/gapAngle (1:ℂ) := by simp [gapAngle]; positivity
    have h := mul_le_mul hhh hgap hg0 (by norm_num)
    unfold contourBudget
    rw [z1,div_le_iff₀ (by positivity)]
    nlinarith only [h,Real.pi_gt_three]
  have hXlog : Real.log X≤50 := (Real.log_le_log X0 hhi).trans (by
    rw [Real.log_pow];norm_num1
    have hc : Real.log 10 ≤ 2.5 := by
      apply (Real.log_le_iff_le_exp (by norm_num)).mpr
      calc (10:ℝ) ≤ (2.718:ℝ)^2*(1+0.5) := by norm_num
           _ ≤ Real.exp 1^2*Real.exp 0.5 := mul_le_mul
             (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
             (by linarith [Real.add_one_le_exp (0.5:ℝ)]) (by norm_num) (by positivity)
           _ = Real.exp 2.5 := by rw [←Real.exp_nat_mul,←Real.exp_add];norm_num
    linarith)
  have hBP := product_log_BP (d:=1) (q:=1) (N:=(2:ℝ)^10) (Y:=0) le_rfl (by positivity) (by norm_num)
  rw [Real.log_pow] at hBP
  have hd : 1≤Real.log (10/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have hdiv : Real.log (BP 1 0/0.355)/Real.log (10/2) ≤ 600 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hd,hBP,Real.log_two_lt_d9]
  have hmul := mul_le_mul hdiv hXlog (Real.log_nonneg X1) (by norm_num)
  have hnorm : ‖Complex.log (X:ℂ)‖ = Real.log X := by
    rw [←Complex.ofReal_log X0.le,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg X1)]
  have hXrt : Real.sqrt X≤10^10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num at hhi ⊢;exact hhi)
  have hu := (mul_le_mul_of_nonneg_left fixed_gamma0 (Real.sqrt_nonneg X)).trans
    (mul_le_mul_of_nonneg_right hXrt (by norm_num : (0:ℝ)≤6000))
  unfold charBudget residueBudget
  simp only [z1,Complex.log_one,sub_zero,hnorm]
  linarith only [hmul,hu,fixed_gamma0,hcont,hlo]

theorem finite_mass_one_point_one {X : ℝ} (rh : RiemannHypothesis)
    (hlo : 10^18≤X) (hhi : X≤10^20) (M : ℕ) :
    ∑ n∈range M,amp X n ≤ 1.001*X := by
  have h1:=finite_mass_at_zero rh (by linarith : 1≤X) (tailTiling 1) (tailTiling 1) M
  linarith only [h1,mass_budget_0_small hlo hhi]
#print axioms finite_mass_one_point_one
end GoldbachEnergy

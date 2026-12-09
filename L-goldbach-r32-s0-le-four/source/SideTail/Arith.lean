module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
/- Extracted, without changing any proof, from pinned Arith.lean: only declarations required by the large tail. See original file for provenance. -/
namespace LeanLab.Zinoviev1997
open Real
theorem log_1e20_ge : (46 : ℝ) ≤ Real.log (10 ^ 20) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : exp 46 = exp 1 ^ 46 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc exp 1 ^ 46 ≤ (2.7182818286 : ℝ) ^ 46 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 46
    _ ≤ 10 ^ 20 := by norm_num

/-- `x³ < 0.0027 e^{x/2}` for `x ≥ 46`, by `e^y ≥ y^12/12!`. -/
theorem cube_lt_exp (x : ℝ) (hx : 46 ≤ x) : x ^ 3 < 0.0027 * exp (x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by linarith) 12
  have h12 : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [h12] at h
  have hx9 : (46 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
  have hx3 : 0 < x ^ 3 := by positivity
  have : x ^ 3 * 8.0e14 < x ^ 3 * x ^ 9 := by
    apply mul_lt_mul_of_pos_left _ hx3; norm_num at hx9 ⊢; linarith
  have : (x / 2) ^ 12 / 479001600 = x ^ 3 * x ^ 9 / (4096 * 479001600) := by ring
  nlinarith

/-- Theorem 3.4 completed with (0.4): `J = e(J₁ + J₂) + θN^{1.5} ln³N` with `J₁ > 0.18N²`,
`|J₂| < 0.179N²` and `|θ| ≤ 1` is positive for every `N ≥ 10^20`. The printed last line
`J > |J₁| - |J₂|` drops the factor `e` and the error term; both are harmless. -/
theorem theorem34_final (N J₁ J₂ θ : ℝ) (hN : 10 ^ 20 ≤ N) (h1 : 0.18 * N ^ 2 < J₁)
    (h2 : |J₂| < 0.179 * N ^ 2) (hθ : |θ| ≤ 1) :
    0 < exp 1 * (J₁ + J₂) + θ * (N * Real.sqrt N) * Real.log N ^ 3 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hL : 46 ≤ Real.log N := le_trans log_1e20_ge (Real.log_le_log (by norm_num) hN)
  have hc := cube_lt_exp (Real.log N) hL
  have hsq : exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; congr 1; ring
  rw [hsq] at hc
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hL3 : 0 < Real.log N ^ 3 := by positivity
  -- the error term is at most N^{1.5} L³ < 0.0027 N²
  have herr : |θ * (N * Real.sqrt N) * Real.log N ^ 3| < 0.0027 * N ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < N * Real.sqrt N), abs_of_pos hL3]
    calc |θ| * (N * Real.sqrt N) * Real.log N ^ 3 ≤ 1 * (N * Real.sqrt N) * Real.log N ^ 3 := by
          gcongr
      _ = N * Real.sqrt N * Real.log N ^ 3 := by ring
      _ < N * Real.sqrt N * (0.0027 * Real.sqrt N) := by gcongr
      _ = 0.0027 * N ^ 2 := by rw [show N * Real.sqrt N * (0.0027 * Real.sqrt N) =
            0.0027 * N * (Real.sqrt N * Real.sqrt N) by ring, hss]; ring
  have he := Real.exp_one_gt_d9
  have hJ : 0.001 * N ^ 2 < J₁ + J₂ := by linarith [(abs_lt.mp h2).1]
  have hN2 : 0 < N ^ 2 := by positivity
  have : exp 1 * (0.001 * N ^ 2) < exp 1 * (J₁ + J₂) :=
    mul_lt_mul_of_pos_left hJ (Real.exp_pos 1)
  have h27 : 0.0027 * N ^ 2 ≤ exp 1 * (0.001 * N ^ 2) := by nlinarith
  linarith [(abs_lt.mp herr).1]

theorem log_ten_bounds : 2.25 < Real.log 10 ∧ Real.log 10 < 2.35 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h : exp 2.25 ^ 4 < 10 ^ 4 := by
      rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 2.25 = ((9 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc exp 1 ^ 9 < 2.7182818286 ^ 9 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        _ < 10 ^ 4 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h : (10 : ℝ) ^ 20 < exp 2.35 ^ 20 := by
      rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 2.35 = ((47 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (10 : ℝ) ^ 20 < 2.7182818283 ^ 47 := by norm_num
        _ < exp 1 ^ 47 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 20 (Real.exp_pos _).le h


end LeanLab.Zinoviev1997

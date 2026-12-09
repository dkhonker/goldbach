import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
namespace GoldbachWork

/-- The larger radix is what makes the final rank linear in d rather than
d log d. This proves the strict numerical gap used in (77). -/
theorem linear_rank_radix_gap (d g : ℝ) (r : ℕ)
    (hd : 1<d) (hlarge : 1≤d*Real.log d)
    (hg : d^(1/4:ℝ)≤g) (hr : 400*d≤(r:ℝ)) :
    16*Real.exp (81*d*Real.log d) < g^r := by
  have hd0 : 0<d := zero_lt_one.trans hd
  have hg0 : 0<g := (Real.rpow_pos_of_pos hd0 _).trans_le hg
  have hlogd : 0<Real.log d := Real.log_pos hd
  have hlogg := Real.log_le_log (Real.rpow_pos_of_pos hd0 (1/4:ℝ)) hg
  rw [Real.log_rpow hd0] at hlogg
  have hlogg0 : 0≤Real.log g := by linarith only [hlogd,hlogg]
  have hrl := mul_le_mul hr hlogg (by linarith only [hlogd]) (by positivity : 0≤(r:ℝ))
  have h16 : Real.log 16≤4 := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith only [h]
  apply (Real.log_lt_log_iff (by positivity) (pow_pos hg0 _)).mp
  rw [Real.log_mul (by norm_num : (16:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow]
  nlinarith only [h16,hlarge,hrl]

end GoldbachWork

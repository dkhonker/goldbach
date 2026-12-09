import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace GoldbachWork

/-- The floor in (88) simultaneously makes the dyadic power feasible and
retains the desired logarithmic gain. -/
theorem dyadic_log_window (x : ℝ) (hx : 1≤x) :
    let J := ⌊Real.log (8*x)/Real.log 2⌋₊
    3 ≤ J ∧ (2:ℝ)^J ≤ 8*x ∧ 1+Real.log x ≤ (J:ℝ) := by
  intro J
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith only [h]
  have hlogx : 0≤Real.log x := Real.log_nonneg hx
  have hxpos : 0<x := zero_lt_one.trans_le hx
  have hlog8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have hsplit : Real.log (8*x) = 3*Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num : (8:ℝ)≠0) hxpos.ne', hlog8]
  have h3 : (3:ℝ) ≤ Real.log (8*x)/Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    linarith only [hsplit,hlogx]
  have hy : 0≤Real.log (8*x)/Real.log 2 := by linarith only [h3]
  have hJ : (J:ℝ) ≤ Real.log (8*x)/Real.log 2 := Nat.floor_le hy
  have hJ' : Real.log (8*x)/Real.log 2 < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog_le : Real.log x ≤ Real.log x/Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    linarith only [mul_le_mul_of_nonneg_left hlog2_le hlogx]
  refine ⟨(Nat.le_floor_iff hy).2 (by exact_mod_cast h3), ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow, ← le_div_iff₀ hlog2]
    exact hJ
  · have he : Real.log (8*x)/Real.log 2 = 3+Real.log x/Real.log 2 := by
      rw [hsplit, add_div, mul_div_assoc, div_self hlog2.ne', mul_one]
    rw [he] at hJ'
    linarith only [hJ',hlog_le]

end GoldbachWork

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace R32S0Four
theorem lower_real_of_nat {n : ℕ} (h : 2*10^19 ≤ n) : 2*(10:ℝ)^19 ≤ (n:ℝ) := by
  exact_mod_cast h
theorem below_high_real {n : ℕ} (h : n < 10^20) : (n:ℝ) < (10:ℝ)^20 := by
  exact_mod_cast h
end R32S0Four

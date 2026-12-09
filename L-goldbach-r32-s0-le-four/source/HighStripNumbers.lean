module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace R32S0Four
theorem high_nat_pair {n : ℕ} (h : 10^20 ≤ n) : 2*10^19 ≤ n :=
  (by decide : (2:ℕ)*10^19≤10^20).trans h
theorem high_real_of_nat {n : ℕ} (h : 10^20 ≤ n) : (10:ℝ)^20 ≤ (n:ℝ) := by
  exact_mod_cast h
theorem high_real_pair {N : ℝ} (h : 10^20 ≤ N) : 2*10^19 ≤ N :=
  (by norm_num : (2:ℝ)*10^19≤10^20).trans h
end R32S0Four

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- Quantitative containment for the radix-lift argument. A coordinate that
has absolute value ≤ ε on the base point and all r generators has absolute
value ≤ g(r+1)ε on each base-g digit sum. -/
theorem phase_box_digit_bound {ι V : Type} [Fintype ι] [AddCommGroup V]
    (χ : V →+ ℝ) (b : V) (v : ι → V) (g : ℕ) (d : ι → Fin g) (ε : ℝ)
    (hb : |χ b|≤ε) (hv : ∀ i, |χ (v i)|≤ε) :
    |χ ((g:ℤ) • b + ∑ i, ((d i).val : ℤ) • v i)| ≤
      (g:ℝ)*((Fintype.card ι:ℝ)+1)*ε := by
  have hg : (0:ℝ)≤g := Nat.cast_nonneg _
  have hbase : |(g:ℝ)*χ b| ≤ (g:ℝ)*ε := by
    rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hb hg
  have hdigit : ∀ i, |((d i).val : ℝ)*χ (v i)| ≤ (g:ℝ)*ε := by
    intro i
    have hdi : ((d i).val : ℝ) ≤ g := by exact_mod_cast (d i).isLt.le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hdi (hv i) (abs_nonneg _) hg
  simp only [map_add, map_sum, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
  calc
    _ ≤ |(g:ℝ)*χ b| + |∑ i, ((d i).val : ℝ)*χ (v i)| := abs_add_le _ _
    _ ≤ (g:ℝ)*ε + ∑ i, |((d i).val : ℝ)*χ (v i)| := by
      exact add_le_add hbase (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (g:ℝ)*ε + ∑ _i : ι, (g:ℝ)*ε := by
      exact add_le_add (le_refl _) (Finset.sum_le_sum (fun i _ => hdigit i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end GoldbachWork

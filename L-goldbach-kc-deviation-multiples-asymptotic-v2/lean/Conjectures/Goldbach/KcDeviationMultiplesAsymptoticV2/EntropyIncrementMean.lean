import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace GoldbachWork
open scoped BigOperators

private theorem sum_successive_growth (H : ℕ→ℝ) (n : ℕ) :
    (∑ i∈Finset.range n, (H (i+2)-H (i+1))) = H (n+1)-H 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      change H (n+1)-H 1+(H (n+2)-H (n+1)) = H (n+2)-H 1
      ring

/-- At a smoothing time ell, decreasing entropy increments bound the
last increment by its mean. This is the exact application of (79) to
the narrow-spectrum KL cutoff. -/
theorem entropy_smoothing_increment (H : ℕ→ℝ) (ell : ℕ) (hell : 0<ell)
    (hdecr : Antitone (fun i => H (i+2)-H (i+1)))
    (d : ℝ) (hH : H (ell+1)-H 1≤d*Real.log (ell+1:ℝ))
    (hcut : d*Real.log (ell+1:ℝ)/(ell:ℝ)≤1/32) :
    H (ell+1)-H ell≤1/32 := by
  have he : (0:ℝ)<ell := Nat.cast_pos.mpr hell
  have hconst :
      (ell:ℝ)*(H (ell+1)-H ell) ≤ H (ell+1)-H 1 := by
    rw [← sum_successive_growth H ell]
    calc
      _ = ∑ _i∈Finset.range ell, (H (ell+1)-H ell) := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hj : i≤ell-1 := by have h := Finset.mem_range.mp hi; omega
        have h := hdecr hj
        have ha : ell-1+2=ell+1 := by omega
        have hb : ell-1+1=ell := by omega
        simpa only [ha,hb] using h
  calc
    _ ≤ (H (ell+1)-H 1)/(ell:ℝ) :=
      (le_div_iff₀ he).mpr (by simpa only [mul_comm] using hconst)
    _ ≤ d*Real.log (ell+1:ℝ)/(ell:ℝ) := div_le_div_of_nonneg_right hH he.le
    _ ≤ _ := hcut

end GoldbachWork

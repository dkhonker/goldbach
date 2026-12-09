import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- Entropy never exceeds the logarithm of the size of a finite support.
The proof handles zero atoms by the convention already built into negMulLog. -/
theorem entropy_le_log_card {ι : Type} (S : Finset ι) (hne : S.Nonempty) (p : ι → ℝ)
    (hp : ∀ x∈S, 0≤p x) (hp1 : ∑ x∈S, p x = 1) :
    (∑ x∈S, Real.negMulLog (p x)) ≤ Real.log (S.card:ℝ) := by
  let n := (S.card:ℝ)
  have hn : 0<n := Nat.cast_pos.mpr hne.card_pos
  have hi (x : ι) (hx : x∈S) :
      Real.negMulLog (p x) - p x * Real.log n ≤ 1/n - p x := by
    by_cases hz : p x = 0
    · have h := div_nonneg (show (0:ℝ)≤1 by norm_num) hn.le
      simpa [hz] using h
    have hp' : 0<p x := lt_of_le_of_ne (hp x hx) (Ne.symm hz)
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos zero_lt_one (mul_pos hn hp'))) hp'.le
    rw [Real.log_div one_ne_zero (mul_ne_zero hn.ne' hz), Real.log_one, zero_sub,
      Real.log_mul hn.ne' hz, mul_sub, mul_one] at hh
    have he : p x*(1/(n*p x)) = 1/n := by field_simp
    rw [he] at hh
    rw [Real.negMulLog]
    linarith only [hh]
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hp1, one_mul] at hs
  change (∑ x∈S, Real.negMulLog (p x))-Real.log n ≤ n*(1/n)-1 at hs
  rw [mul_one_div_cancel hn.ne',sub_self] at hs
  exact sub_nonpos.mp hs

/-- A half-mass subset of a nearly maximum-entropy law has large relative
size, exactly with the constants used to size the narrow Bohr box. -/
theorem entropy_half_mass_subset_size (a s h d w : ℝ)
    (ha : 0<a) (hs : 0<s) (hsa : s≤a) (hw : 1/2≤w)
    (hlow : Real.log a-2*d≤h)
    (hhigh : h≤Real.log 2 + w*Real.log s + (1-w)*Real.log a) :
    a*Real.exp (-4*d)/4 ≤ s := by
  have hlog : 0≤Real.log a-Real.log s :=
    sub_nonneg.mpr (Real.log_le_log hs hsa)
  have hgap := mul_le_mul_of_nonneg_right hw hlog
  have hsmall : Real.log a-4*d-2*Real.log 2≤Real.log s := by
    nlinarith only [hlow,hhigh,hgap]
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  apply (Real.log_le_log_iff (by positivity) hs).1
  rw [Real.log_div (mul_pos ha (Real.exp_pos _)).ne' (by norm_num),
    Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp,h4]
  linarith only [hsmall]

end GoldbachWork

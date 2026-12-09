import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- Rényi-2 collision mass lower bound using the pointwise tangent to log;
this is the input to Parseval for the wide Bohr set. -/
theorem entropy_collision_lower {ι : Type} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i∈s, 0≤p i) (hp1 : ∑ i∈s, p i=1) :
    Real.exp (-(∑ i∈s, Real.negMulLog (p i))) ≤ ∑ i∈s, (p i)^2 := by
  let z := ∑ i∈s, (p i)^2
  have hz : 0 < z := by
    by_contra! hz
    have he : z=0 := le_antisymm hz (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have he' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : ι) (_ : i ∈ s) => sq_nonneg (p i))).mp he
    have hp0 : ∑ i∈s, p i=0 :=
      Finset.sum_eq_zero (fun i hi => eq_zero_of_pow_eq_zero (he' i hi))
    linarith only [hp0,hp1]
  have hpt (i : ι) (hi : i∈s) :
      -Real.negMulLog (p i) - p i * Real.log z ≤ (p i)^2/z-p i := by
    by_cases h0 : p i = 0
    · simp [h0]
    have hpos := lt_of_le_of_ne (hp i hi) (Ne.symm h0)
    have hl := Real.log_le_sub_one_of_pos (div_pos hpos hz)
    have hl' := mul_le_mul_of_nonneg_left hl (hp i hi)
    rw [Real.log_div h0 hz.ne'] at hl'
    rw [Real.negMulLog]
    rw [mul_sub (p i) (p i / z) 1, ← mul_div_assoc, ← pow_two, mul_one] at hl'
    linarith only [hl']
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, hp1, one_mul] at hsum
  change -(∑ i∈s, Real.negMulLog (p i)) - Real.log z ≤ z/z-1 at hsum
  rw [div_self hz.ne', sub_self] at hsum
  exact (Real.exp_le_exp.mpr (sub_nonpos.mp hsum)).trans_eq (Real.exp_log hz)

end GoldbachWork

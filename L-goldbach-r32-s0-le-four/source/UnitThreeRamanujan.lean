module
public import SideTail.Ramanujan
public import UnitThreeSingular
@[expose] public section
/- Adapted from the pinned upstream Ramanujan assembly; Apache-2.0. -/
open Finset
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius
open TernaryGoldbach (e)
namespace GoldbachSingular
private def unitsBelow (q : ℕ) := (range q).filter (fun b => Nat.Coprime b q)

private theorem coef_eq {N q : ℕ} (hq : 1 ≤ q) :
    ((μ q : ℂ) / q.totient) ^ 3 * ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
      (coefN N q : ℂ) := by
  unfold coefN
  split_ifs with hsq
  · have hR := moebius_mul_ramanujan hsq N
    have hB : unitsBelow q = (range q).filter q.Coprime := by
      unfold unitsBelow
      exact filter_congr fun b _ => Nat.coprime_comm
    have hsum : ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
        (starRingEnd ℂ) (∑ a ∈ (range q).filter q.Coprime, e (a * N / q)) := by
      rw [hB, map_sum]; refine sum_congr rfl fun b _ => ?_
      rw [← e_neg_eq_conj]; congr 1; ring
    have hconj : (μ q : ℂ) * ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
        ((∏ p ∈ q.primeFactors, (1 - divW N p) : ℝ) : ℂ) := by
      rw [hsum, show (μ q : ℂ) = (starRingEnd ℂ) (μ q) by simp, ← map_mul, hR, Complex.conj_ofReal]
    rw [div_pow, moebius_cube, div_mul_eq_mul_div, hconj]
    have ht : ((q.totient : ℕ) : ℂ) = ((∏ p ∈ q.primeFactors, ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← totient_of_squarefree hsq]; push_cast; rfl
    rw [ht]
    unfold aP
    rw [prod_div_distrib, prod_pow]
    push_cast; ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp


theorem truncated_ramanujan_lower_unit3 {N Q : ℕ} (ho : Odd N) (hn3 : ¬3∣N) (hQ : 400 ≤ Q) :
    1.939 ≤ (∑ q ∈ Icc 1 Q, fourierCoefficient N q).re := by
  have eq : ∀ q ∈ Icc 1 Q, fourierCoefficient N q = (coefN N q : ℂ) :=
    fun q hq => coef_eq (mem_Icc.mp hq).1
  rw [sum_congr rfl eq, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact truncated_lower_unit3 ho hn3 hQ

#print axioms truncated_ramanujan_lower_unit3
end GoldbachSingular

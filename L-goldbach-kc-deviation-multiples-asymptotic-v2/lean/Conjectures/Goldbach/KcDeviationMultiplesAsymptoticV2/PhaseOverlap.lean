import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- Square-loss comparison on the common part of two measures.  The
argument works directly in the metric space containing the two phases. -/
theorem common_mass_forces_phase_closeness {ι M : Type} [PseudoMetricSpace M]
    (s : Finset ι) (p q : ι → ℝ) (f : ι → M) (v w : M) (ε : ℝ)
    (hε : 0 ≤ ε) (hp : ∀ i∈s, 0≤p i) (hq : ∀ i∈s, 0≤q i)
    (hm : (1:ℝ)/2 ≤ ∑ i∈s, min (p i) (q i))
    (hv : ∑ i∈s, p i * dist (f i) v ^ 2 ≤ 2*ε^2)
    (hw : ∑ i∈s, q i * dist (f i) w ^ 2 ≤ 2*ε^2) :
    dist v w ≤ 4*ε := by
  have ht (i : ι) : dist v w ^ 2 ≤ 2*(dist (f i) v ^ 2) + 2*(dist (f i) w ^ 2) := by
    have hd : dist v w ≤ dist (f i) v + dist (f i) w := by
      rw [dist_comm (f i) v]
      exact dist_triangle v (f i) w
    have hds := pow_le_pow_left₀ dist_nonneg hd 2
    nlinarith only [hds, sq_nonneg (dist (f i) v - dist (f i) w)]
  have hs : (∑ i∈s, min (p i) (q i))*dist v w ^ 2 ≤ 8*ε^2 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i∈s, (2*(p i*dist (f i) v ^ 2) + 2*(q i*dist (f i) w ^ 2)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h₁ := mul_le_mul_of_nonneg_left (ht i) (le_min (hp i hi) (hq i hi))
        have h₂ := mul_le_mul_of_nonneg_right (min_le_left (p i) (q i))
          (sq_nonneg (dist (f i) v))
        have h₃ := mul_le_mul_of_nonneg_right (min_le_right (p i) (q i))
          (sq_nonneg (dist (f i) w))
        nlinarith only [h₁,h₂,h₃]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith only [hv,hw]
  have hb := mul_le_mul_of_nonneg_right hm (sq_nonneg (dist v w))
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hε)
  nlinarith only [hs,hb]

/-- For a representative in [−1/2,1/2], the full-circle chord is at
least four times the magnitude of its phase, as used in Lemma 15. -/
theorem unit_circle_chord_ge_phase (x : ℝ) (hx : |x| ≤ 1/2) :
    4*|x| ≤ ‖circleMap 0 1 (2*Real.pi*x) - 1‖ := by
  have hx' : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hx'
  have hs' : 2*|x| ≤ |Real.sin (Real.pi*x)| := by
    rwa [abs_mul, abs_of_pos Real.pi_pos, show
      2/Real.pi*(Real.pi*|x|) = 2*|x| by field_simp] at hs
  have hsq : ‖circleMap 0 1 (2*Real.pi*x) - 1‖ ^ 2 =
      (2*|Real.sin (Real.pi*x)|)^2 := by
    have h := norm_circleMap_sub_circleMap_sq 0 1 1 (2*Real.pi*x) 0
    have hzero : circleMap 0 1 0 = 1 := by simp [circleMap]
    rw [hzero, sub_zero] at h
    rw [h, mul_pow, sq_abs, Real.sin_sq_eq_half_sub,
      show 2*(Real.pi*x)=2*Real.pi*x by ring]
    ring
  have hn : 2*|Real.sin (Real.pi*x)| ≤ ‖circleMap 0 1 (2*Real.pi*x) - 1‖ :=
    le_of_sq_le_sq hsq.ge (norm_nonneg _)
  linarith only [hs',hn]

end GoldbachWork

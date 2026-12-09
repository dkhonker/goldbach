import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- Width 1/8 gives the exact lower bound 1/2 on the square modulus of
the characteristic function, for any probability mass on the wide box. -/
theorem wide_phase_fourier_sq_ge_half {ι : Type} (s : Finset ι) (p v : ι → ℝ)
    (hp : ∀ i∈s, 0≤p i) (hp1 : ∑ i∈s, p i=1)
    (hphase : ∀ i∈s, ∃ k : ℤ, |v i+k|≤1/8) :
    (1:ℝ)/2 ≤ ‖∑ i∈s, (p i:ℂ)*circleMap 0 1 (2*Real.pi*v i)‖^2 := by
  have hcos (i : ι) (hi : i∈s) : Real.sqrt 2/2 ≤ Real.cos (2*Real.pi*v i) := by
    obtain ⟨k,hk⟩ := hphase i hi
    have hφ : |2*Real.pi*(v i+k)|≤Real.pi/4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0≤2*Real.pi)]
      have h := mul_le_mul_of_nonneg_left hk (by positivity : 0≤2*Real.pi)
      linarith only [h]
    rw [← Real.cos_pi_div_four]
    rw [← Real.cos_add_int_mul_two_pi (2*Real.pi*v i) k, show
      2*Real.pi*v i + (k:ℝ)*(2*Real.pi) = 2*Real.pi*(v i+k) by ring, ← Real.cos_abs (2*Real.pi*(v i+k))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hφ
  let z := ∑ i∈s, (p i:ℂ)*circleMap 0 1 (2*Real.pi*v i)
  have hRe : Real.sqrt 2/2 ≤ z.re := by
    change Real.sqrt 2/2 ≤ (∑ i∈s, (p i:ℂ)*circleMap 0 1 (2*Real.pi*v i)).re
    rw [Complex.re_sum]
    calc
      _ = ∑ i∈s, p i*(Real.sqrt 2/2) := by rw [← Finset.sum_mul,hp1,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
          circleMap_zero_re,one_mul] using mul_le_mul_of_nonneg_left (hcos i hi) (hp i hi)
  have hnorm : Real.sqrt 2/2 ≤ ‖z‖ := hRe.trans (Complex.re_le_norm _)
  have hs := pow_le_pow_left₀ (by positivity : 0≤Real.sqrt 2/2) hnorm 2
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hs
  convert hs using 1 <;> norm_num

end GoldbachWork

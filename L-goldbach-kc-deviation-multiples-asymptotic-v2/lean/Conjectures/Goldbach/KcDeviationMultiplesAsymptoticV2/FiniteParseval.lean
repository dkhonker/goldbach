import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace GoldbachWork
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory AddCircle
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Exact finite Fourier Parseval on the unit torus with normalized Haar
measure. This applies to every finite probability law and convolution. -/
theorem finite_torus_parseval (s : Finset ℤ) (p : ℤ → ℂ) :
    (∫ x : AddCircle (1:ℝ), ‖∑ i∈s, p i * fourier i x‖^2
       ∂haarAddCircle) = ∑ i∈s, ‖p i‖^2 := by
  let f : C(AddCircle (1:ℝ),ℂ) := ∑ i∈s, p i • fourier i
  have hf (x : AddCircle (1:ℝ)) : f x = ∑ i∈s, p i*fourier i x := by
    simp only [f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have h₁ := (@orthonormal_fourier (1:ℝ) inferInstance).inner_sum p p s
  have he : ContinuousMap.toLp 2 haarAddCircle ℂ f =
      ∑ i∈s, p i • fourierLp (T := 1) 2 i := by
    simp only [f, map_sum, map_smul] <;> rfl
  have h : (∫ x : AddCircle (1:ℝ), ((‖f x‖^2:ℝ):ℂ) ∂haarAddCircle) =
      ∑ i∈s, ((‖p i‖^2:ℝ):ℂ) := by
    calc
      _ = ⟪ContinuousMap.toLp 2 haarAddCircle ℂ f,
          ContinuousMap.toLp 2 haarAddCircle ℂ f⟫_ℂ := by
        rw [ContinuousMap.inner_toLp]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (f x)).symm)
      _ = _ := by rw [he]; simpa only [Complex.conj_mul', Complex.ofReal_pow] using h₁
  rw [integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  simpa only [hf] using hre

end GoldbachWork

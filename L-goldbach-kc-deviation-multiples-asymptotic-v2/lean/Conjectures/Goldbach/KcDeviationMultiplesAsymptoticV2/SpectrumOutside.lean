import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
namespace GoldbachWork
open MeasureTheory

/-- The elementary exponential envelope used on the complement of the
large spectrum. No small-phase approximation is needed. -/
theorem small_spectrum_power (a eps : ℝ) (m : ℕ) (ha : 0≤a) (hsm : a≤1-eps^2) :
    a^(2*m) ≤ Real.exp (-(2*(m:ℝ))*eps^2) := by
  have hExp := Real.add_one_le_exp (-(eps^2))
  have hb : a≤Real.exp (-(eps^2)) := by linarith only [hsm,hExp]
  calc
    _ ≤ (Real.exp (-(eps^2)))^(2*m) := pow_le_pow_left₀ ha hb _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- Integrating the low-frequency complement loses at most the pointwise
envelope times the total certified Fourier mass of the other factor. -/
theorem outside_spectrum_integral {X : Type} [MeasurableSpace X]
    (mu : Measure X) (Γ : Set X) (hΓ : MeasurableSet Γ)
    (f g : X → ℝ) (hf : Integrable f mu) (hg : Integrable g mu)
    (C : ℝ) (hC : 0≤C) (hgn : ∀ x, 0≤g x)
    (hout : ∀ x∉Γ, f x≤C*g x) :
    (∫ x in Γᶜ, f x ∂mu) ≤ C*(∫ x, g x ∂mu) := by
  rw [← integral_indicator hΓ.compl, ← integral_const_mul]
  exact integral_mono (hf.integrableOn.integrable_indicator hΓ.compl) (hg.const_mul C)
    (fun x => by
      by_cases hx : x∈Γᶜ
      · rw [Set.indicator_of_mem hx]
        exact hout x hx
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg hC (hgn x))

end GoldbachWork

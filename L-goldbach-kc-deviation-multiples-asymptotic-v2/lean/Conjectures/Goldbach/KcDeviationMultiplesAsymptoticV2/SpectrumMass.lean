import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
namespace GoldbachWork
open MeasureTheory

/-- The quantitative large-spectrum step. If at least half the certified
mass lies on the large spectrum Γ, test Fourier mass on any wide-box
finite subset to bound its cardinality. -/
theorem spectrum_mass_bounds_cardinality {X : Type} [MeasurableSpace X]
    (mu : Measure X) (Γ : Set X) (hΓ : MeasurableSet Γ)
    (f g : X → ℝ) (hf : Integrable f mu) (hg : Integrable g mu)
    (L q : ℝ) (hL : 0<L) (hq : 0<q)
    (htotal : L ≤ ∫ x, f x ∂mu)
    (hout : (∫ x in Γᶜ, f x ∂mu) ≤ L/2)
    (hcap : ∀ x∈Γ, f x≤1)
    (hwide : ∀ x∈Γ, (1:ℝ)/2≤g x) (hgn : ∀ x, 0≤g x)
    (hparseval : (∫ x, g x ∂mu) = 1/q) :
    q ≤ 4/L := by
  have hsplit := integral_add_compl hΓ hf
  have hin : L/2 ≤ ∫ x in Γ, f x ∂mu := by linarith only [hsplit,htotal,hout]
  have hi : Integrable (Γ.indicator f) mu := hf.integrableOn.integrable_indicator hΓ
  have hmono : (∫ x, (1/2:ℝ)*Γ.indicator f x ∂mu) ≤ ∫ x, g x ∂mu :=
    integral_mono (hi.const_mul _) hg (fun x => by
      by_cases hx : x∈Γ
      · rw [Set.indicator_of_mem hx]
        linarith only [hcap x hx,hwide x hx]
      · rw [Set.indicator_of_notMem hx, mul_zero]
        exact hgn x)
  rw [integral_const_mul, integral_indicator hΓ,hparseval] at hmono
  have hh : L/4 ≤ 1/q := by linarith only [hin,hmono]
  have hh' := (div_le_div_iff₀ (show (0:ℝ)<4 by norm_num) hq).mp hh
  exact (le_div_iff₀ hL).2 (by linarith only [hh',mul_comm q L])

end GoldbachWork

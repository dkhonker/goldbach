import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators ComplexConjugate

/-- A large Fourier coefficient forces squared concentration at a unit
phase, with the constant used before the Bohr set packing. -/
theorem large_mean_near_unit_phase {ι : Type} (s : Finset ι) (p : ι → ℝ)
    (f : ι → ℂ) (δ : ℝ) (hδ : δ<1) (h1 : ∑ i∈s, p i=1)
    (hf : ∀ i∈s, ‖f i‖=1)
    (hbig : 1-δ ≤ ‖∑ i∈s, (p i:ℂ)*f i‖) :
    ∃ v : ℂ, ‖v‖=1 ∧ ∑ i∈s, p i * ‖f i-v‖^2 ≤ 2*δ := by
  let z := ∑ i∈s, (p i:ℂ)*f i
  have hz : 0<‖z‖ := (sub_pos.mpr hδ).trans_le hbig
  let v := z / (‖z‖:ℂ)
  have hv : ‖v‖=1 := by
    dsimp only [v]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne']
  have hmean : (z * conj v).re = ‖z‖ := by
    dsimp only [v]
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, pow_two,
      mul_div_cancel_right₀ _ hz.ne']
  have hRe : (∑ i∈s, p i * (f i*conj v).re) = ‖z‖ := by
    rw [← hmean]
    dsimp only [z]
    rw [Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, Complex.mul_re]
    simp
  refine ⟨v,hv,?_⟩
  calc
    _ = ∑ i∈s, (2*p i - 2*(p i*(f i*conj v).re)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq (f i), Complex.normSq_eq_norm_sq v, hf i hi,hv]
      ring
    _ = 2*(1-‖z‖) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hRe]
      ring
    _ ≤ _ := by linarith only [hbig]

end GoldbachWork

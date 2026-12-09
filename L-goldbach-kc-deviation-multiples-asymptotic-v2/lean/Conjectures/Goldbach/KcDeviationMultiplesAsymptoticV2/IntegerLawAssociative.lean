import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerProbabilityLaw
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
namespace GoldbachWork
open scoped BigOperators Pointwise
open MeasureTheory AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Fourier recovery of each atomic mass of a finite integer law. -/
theorem torusMass_coefficient (s : Finset ℤ) (p : ℤ→ℝ) (n : ℤ) :
    fourierCoeff (torusMass s p) n = if n∈s then (p n:ℂ) else 0 := by
  classical
  have he : (torusMass s p : AddCircle (1:ℝ)→ℂ) =
      ∑ i∈s, (fun x : AddCircle (1:ℝ) => (p i:ℂ)*fourier i x) := by
    funext x
    simp only [torusMass_apply,Finset.sum_apply]
  rw [he,fourierCoeff.sum,Finset.sum_apply]
  · simp only [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply,
      mul_ite,mul_one,mul_zero]
    exact Finset.sum_ite_eq _ _ _
  · intro i _
    exact (continuous_const.mul (map_continuous (fourier i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

namespace IntegerLaw

theorem convolve_support (X Y : IntegerLaw) :
    (X.convolve Y).support=X.support+Y.support := by
  ext z
  change z∈(X.support.product Y.support).image (fun ij => ij.1+ij.2) ↔ _
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

/-- Equality of Fourier polynomials on the same finite support forces
equality of the mass tables on that support, including zero atoms. -/
theorem eq_mass_of_fourier_eq (X Y : IntegerLaw)
    (hS : X.support=Y.support) (hF : ∀ t, X.fourier t=Y.fourier t)
    (n : ℤ) (hn : n∈X.support) :
    X.mass n=Y.mass n := by
  have he : (X.fourier : AddCircle (1:ℝ)→ℂ)=Y.fourier := funext hF
  have hc := congrArg (fun f : AddCircle (1:ℝ)→ℂ => fourierCoeff f n) he
  change fourierCoeff (torusMass X.support X.mass) n =
    fourierCoeff (torusMass Y.support Y.mass) n at hc
  rw [torusMass_coefficient,torusMass_coefficient,if_pos hn,if_pos (hS ▸ hn)] at hc
  exact_mod_cast hc

theorem entropy_of_same_fourier (X Y : IntegerLaw) (hS : X.support=Y.support)
    (hF : ∀ t, X.fourier t=Y.fourier t) :
    X.entropy=Y.entropy := by
  unfold entropy
  rw [← hS]
  exact Finset.sum_congr rfl fun n hn => by rw [eq_mass_of_fourier_eq X Y hS hF n hn]

theorem convolve_assoc_support (X Y Z : IntegerLaw) :
    ((X.convolve Y).convolve Z).support=(X.convolve (Y.convolve Z)).support := by
  simp only [convolve_support,add_assoc]

theorem convolve_assoc_mass (X Y Z : IntegerLaw) (n : ℤ)
    (hn : n∈((X.convolve Y).convolve Z).support) :
    ((X.convolve Y).convolve Z).mass n=(X.convolve (Y.convolve Z)).mass n :=
  eq_mass_of_fourier_eq _ _ (convolve_assoc_support X Y Z)
    (fun t => by simp only [convolve_fourier,mul_assoc]) n hn

/-- Entropy is invariant under reassociation of the three independent
summands. The atom recovery ensures this is a statement about actual
probability masses, not just a formal characteristic-function analogy. -/
theorem convolve_assoc_entropy (X Y Z : IntegerLaw) :
    ((X.convolve Y).convolve Z).entropy=(X.convolve (Y.convolve Z)).entropy :=
  entropy_of_same_fourier _ _ (convolve_assoc_support X Y Z)
    (fun t => by simp only [convolve_fourier,mul_assoc])

end IntegerLaw
end GoldbachWork

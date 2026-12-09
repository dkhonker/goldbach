import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Finset.Prod
namespace GoldbachWork
open scoped BigOperators Pointwise

noncomputable def finiteFourier {T : ℝ} (s : Finset ℤ) (a : ℤ → ℂ) (x : AddCircle T) : ℂ :=
  ∑ i∈s, a i*fourier i x

noncomputable def sumFiberMass (s t : Finset ℤ) (a b : ℤ → ℂ) (z : ℤ) : ℂ :=
  ∑ ij∈(s.product t).filter (fun ij => ij.1+ij.2=z), a ij.1*b ij.2

/-- The polynomial of the finite convolution is the product of the two
polynomials.  The range of the addition map supplies the exact support. -/
theorem finite_fourier_convolution {T : ℝ} (s t : Finset ℤ) (a b : ℤ → ℂ)
    (x : AddCircle T) :
    finiteFourier ((s.product t).image (fun ij => ij.1+ij.2))
      (sumFiberMass s t a b) x =
    finiteFourier s a x * finiteFourier t b x := by
  let P := s.product t
  let d : ℤ × ℤ → ℤ := fun ij => ij.1+ij.2
  have hmap : ∀ ij∈P, d ij∈P.image d := fun i hi => Finset.mem_image_of_mem _ hi
  unfold finiteFourier
  change (∑ z∈P.image d, sumFiberMass s t a b z * fourier z x) = _
  calc
    _ = ∑ z∈P.image d, ∑ ij∈P.filter (fun ij => d ij=z), (a ij.1*b ij.2)*fourier (d ij) x := by
      apply Finset.sum_congr rfl
      intro z hz
      unfold sumFiberMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hi
      have eqz := (Finset.mem_filter.mp hi).2
      rw [show d ij=z from eqz]
    _ = ∑ ij∈P, (a ij.1*b ij.2)*fourier (d ij) x :=
      Finset.sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      dsimp only [P,d]
      change (∑ ij∈s ×ˢ t, (a ij.1*b ij.2)*fourier (ij.1+ij.2) x) = _
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (a i*b j)*fourier (i+j) x = (a i*fourier i x)*(b j*fourier j x)
      rw [fourier_add]
      ac_rfl

end GoldbachWork

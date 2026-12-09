import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyFourierMass
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FourierConvolution
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyTranslations
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
open scoped BigOperators Pointwise

/-- A finite probability law on integers with its chosen finite summation
support. Its mass values outside the declared support are unused. -/
structure IntegerLaw where
  support : Finset ℤ
  mass : ℤ→ℝ
  nonneg : ∀ i∈support, 0≤mass i
  total : ∑ i∈support, mass i=1

namespace IntegerLaw

noncomputable def fourier (p : IntegerLaw) := torusMass p.support p.mass

noncomputable def entropy (p : IntegerLaw) : ℝ :=
  ∑ i∈p.support, Real.negMulLog (p.mass i)

noncomputable def uniform (s : Finset ℤ) (hs : s.Nonempty) : IntegerLaw where
  support := s
  mass := fun _ => 1/(s.card:ℝ)
  nonneg := fun _ _ => by positivity
  total := by
    have h : (0:ℝ)<s.card := Nat.cast_pos.mpr hs.card_pos
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div_cancel h.ne']

noncomputable def zeroPoint : IntegerLaw where
  support := {0}
  mass := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  total := Finset.sum_singleton _ _

/-- Convolution implemented as the mass pushforward under addition. -/
noncomputable def convolve (X Y : IntegerLaw) : IntegerLaw where
  support := (X.support.product Y.support).image (fun ij => ij.1+ij.2)
  mass := fun z => ∑ ij∈(X.support.product Y.support).filter (fun ij => ij.1+ij.2=z),
    X.mass ij.1 * Y.mass ij.2
  nonneg := by
    intro _ _
    apply Finset.sum_nonneg
    intro ij hij
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    exact mul_nonneg (X.nonneg _ hx) (Y.nonneg _ hy)
  total := by
    rw [Finset.sum_fiberwise_of_maps_to (fun ij hi => Finset.mem_image_of_mem _ hi)]
    change (∑ i∈X.support ×ˢ Y.support, X.mass i.1*Y.mass i.2)=1
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum,Y.total,X.total,one_mul,mul_one]

theorem convolve_fourier (X Y : IntegerLaw) (t : AddCircle (1:ℝ)) :
    (convolve X Y).fourier t = X.fourier t*Y.fourier t := by
  have h := finite_fourier_convolution X.support Y.support
    (fun i => (X.mass i:ℂ)) (fun i => (Y.mass i:ℂ)) t
  simp only [IntegerLaw.fourier, torusMass_apply]
  simpa only [finiteFourier, sumFiberMass, convolve, Complex.ofReal_sum,Complex.ofReal_mul] using h

noncomputable def power (X : IntegerLaw) : ℕ → IntegerLaw
  | 0 => zeroPoint
  | n+1 => convolve (power X n) X

theorem power_fourier (X : IntegerLaw) (n : ℕ) (t : AddCircle (1:ℝ)) :
    (power X n).fourier t = (X.fourier t)^n := by
  induction n with
  | zero => simp [power,fourier,torusMass_apply,zeroPoint]
  | succ n ih => rw [power,convolve_fourier,ih,pow_succ]

/-- The exact spectral size theorem for the m-fold smoothed law, with its
Fourier factorization now discharged by finite convolution. -/
theorem wide_bohr_size_of_convolution
    (A : Finset ℤ) (hA : A.Nonempty) (Y : IntegerLaw) (m : ℕ) (eps D : ℝ)
    (hH : ((power Y m).convolve (uniform A hA)).entropy ≤ Real.log (A.card:ℝ)+D)
    (hdamp : D+Real.log 2 ≤ 2*(m:ℝ)*eps^2) :
    let Γ : Set (AddCircle (1:ℝ)) := {t | 1-eps^2≤‖Y.fourier t‖}
    ∃ nu : Γ→ℝ, (∀ t : Γ, (nu t : AddCircle (1:ℝ))=t.val) ∧
      ∃ W : Finset ℤ, (↑W : Set ℤ)=realBohr nu (1/8) ∧
        (W.card:ℝ) ≤ 4*(A.card:ℝ)*Real.exp D := by
  let Z := (power Y m).convolve (uniform A hA)
  apply wide_bohr_size_from_smoothed_entropy A Y.support Z.support hA Y.mass Z.mass m eps D
    Y.nonneg Y.total Z.nonneg Z.total hH hdamp
  intro t
  change Z.fourier t = (Y.fourier t)^m*(uniform A hA).fourier t
  rw [show Z=(power Y m).convolve (uniform A hA) from rfl,convolve_fourier,power_fourier]

/-- The law of an integer sum is the mixture of translates of the first
law, by the second law's independent distribution. -/
theorem convolve_mass_right (X Y : IntegerLaw) (z : ℤ) :
    (convolve X Y).mass z = ∑ j∈Y.support, Y.mass j *
      (if z-j∈X.support then X.mass (z-j) else 0) := by
  classical
  unfold convolve
  dsimp only
  rw [Finset.sum_filter]
  change (∑ ij∈X.support ×ˢ Y.support, if ij.1+ij.2=z
      then X.mass ij.1*Y.mass ij.2 else 0) = _
  rw [Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [show ∀ i : ℤ, i+j=z ↔ i=z-j by intro i; omega, Finset.sum_ite_eq']
  split_ifs <;> ring

theorem entropy_le_convolve_right (X Y : IntegerLaw) :
    X.entropy≤(X.convolve Y).entropy := by
  have hcov (j : ℤ) (hj : j∈Y.support) :
      X.support.image (fun x => x+j) ⊆ (convolve X Y).support := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨(x,j),Finset.mem_product.mpr ⟨hx,hj⟩,rfl⟩
  have h := entropy_mixture_of_translations Y.support X.support (convolve X Y).support
    X.mass id Y.mass X.nonneg Y.nonneg Y.total hcov
  change finiteEntropy X.support X.mass ≤ finiteEntropy (convolve X Y).support (convolve X Y).mass
  have he : (convolve X Y).mass = fun z => ∑ j∈Y.support, Y.mass j*
      (if z-j∈X.support then X.mass (z-j) else 0) := funext (convolve_mass_right X Y)
  rw [he]
  exact h

theorem power_entropy_monotone (X : IntegerLaw) : Monotone (fun n => (power X n).entropy) := by
  apply monotone_nat_of_le_succ
  intro n
  exact entropy_le_convolve_right (power X n) X

end IntegerLaw
end GoldbachWork

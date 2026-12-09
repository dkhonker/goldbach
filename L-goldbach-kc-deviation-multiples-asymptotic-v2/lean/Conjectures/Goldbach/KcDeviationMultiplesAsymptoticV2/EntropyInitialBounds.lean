import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDistance
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

/-- The small-doubling set gives a uniformly small entropic-distance
test pair, by Ruzsa's triangle inequality and maximum entropy. -/
theorem uniform_distance_le_two_log_doubling
    (A : Finset ℤ) (hA : A.Nonempty) (K : ℝ) (hK : 1≤K)
    (hD : ((A+A).card:ℝ)≤K*(A.card:ℝ)) :
    (uniform A hA).distance (uniform A hA)≤2*Real.log K := by
  have ha : (0:ℝ)<A.card := Nat.cast_pos.mpr hA.card_pos
  have hk0 : 0<K := zero_lt_one.trans_le hK
  let U := uniform A hA
  let V := U.convolve U.reflect
  have hV : V.support⊆A-A := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨p,hp,hp'⟩ := Finset.mem_image.mp hy
    have he' : x-p=z := by
      change -p=y at hp'
      change x+y=z at he
      rw [← hp'] at he
      simpa [sub_eq_add_neg] using he
    exact Finset.mem_sub.mpr ⟨x,hx,p,hp,he'⟩
  have hVne : V.support.Nonempty := by
    by_contra! h
    have ht := V.total
    rw [h,Finset.sum_empty] at ht
    norm_num at ht
  have hVc : (0:ℝ)<V.support.card := Nat.cast_pos.mpr hVne.card_pos
  have hR : ((A-A).card:ℝ)*(A.card:ℝ)≤((A+A).card:ℝ)*((A+A).card:ℝ) := by
    exact_mod_cast Finset.ruzsa_triangle_inequality_sub_add_add A A A
  have hP : ((A-A).card:ℝ)≤K^2*(A.card:ℝ) := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    calc
      _ ≤ _ := hR
      _ ≤ (K*(A.card:ℝ))*(K*(A.card:ℝ)) :=
        mul_le_mul hD hD (Nat.cast_nonneg _) (mul_nonneg hk0.le ha.le)
      _ = _ := by ring
  have hVz : (V.support.card:ℝ)≤K^2*(A.card:ℝ) :=
    (by exact_mod_cast Finset.card_le_card hV : (V.support.card:ℝ)≤((A-A).card:ℝ)).trans hP
  have hlog := Real.log_le_log hVc hVz
  rw [Real.log_mul (pow_ne_zero 2 hk0.ne') ha.ne',Real.log_pow] at hlog
  have hent := entropy_le_log_card V.support hVne V.mass V.nonneg V.total
  change V.entropy ≤ Real.log (V.support.card:ℝ) at hent
  norm_num at hlog
  change V.entropy - (U.entropy+U.entropy)/2 ≤ _
  dsimp only [U]
  rw [entropy_uniform]
  linarith only [hlog,hent]

/-- Numerically extract the individual initial entropy-distance bounds
from the variational comparison with the uniform test pair. -/
theorem initial_distance_bounds (X Y U : IntegerLaw) (lambda D : ℝ)
    (hl : 0<lambda) (hl' : lambda≤1/4) (hD : 0≤D)
    (hU : U.distance U≤2*D)
    (hmin : X.distance Y+lambda*(X.distance U+Y.distance U)≤(1+2*lambda)*U.distance U) :
    X.distance Y≤3*D ∧ X.distance U≤3*D/lambda := by
  have hcoef : 0≤1+2*lambda := by linarith only [hl]
  have h₁ := mul_le_mul_of_nonneg_left hU hcoef
  have h₂ := mul_le_mul_of_nonneg_right (show 1+2*lambda≤3/2 by linarith only [hl']) (by positivity : 0≤2*D)
  have h₃ : X.distance Y+lambda*(X.distance U+Y.distance U)≤3*D := by linarith only [hmin,h₁,h₂]
  have hxy := distance_nonneg X Y
  have hxu := distance_nonneg X U
  have hyu := distance_nonneg Y U
  have hp := mul_nonneg hl.le (add_nonneg hxu hyu)
  have hp' := mul_nonneg hl.le hyu
  refine ⟨by linarith only [h₃,hp], (le_div_iff₀ hl).2 ?_⟩
  nlinarith only [h₃,hxy,hp']

end IntegerLaw
end GoldbachWork

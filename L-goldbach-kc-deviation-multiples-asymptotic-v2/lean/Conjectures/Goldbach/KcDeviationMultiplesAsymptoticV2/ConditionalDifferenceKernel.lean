import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawConditionalRows
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDifferenceKernel
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

theorem pair_difference_mass (X Y : IntegerLaw) (t : ℤ) :
    (∑ ab∈X.support ×ˢ Y.support,
        if ab.1-ab.2=t then X.mass ab.1*Y.mass ab.2 else 0) =
      (X.convolve Y.reflect).mass t := by
  classical
  rw [Finset.sum_product,difference_mass_left]
  apply Finset.sum_congr rfl
  intro a _
  simp only [show ∀ b : ℤ, a-b=t ↔ b=a-t by intro b; omega,Finset.sum_ite_eq']
  unfold atPoint
  split_ifs <;> ring

/-- The difference of two translated independent laws is the translate
of their difference, with the exact sign on both shifts. -/
theorem shifted_pair_difference_mass (P Q : IntegerLaw) (S T : Finset ℤ)
    (a b t : ℤ) (hS : P.support.image (fun x => a+x)⊆S)
    (hT : Q.support.image (fun y => b+y)⊆T) :
    (∑ st∈S ×ˢ T, if st.1-st.2=t then P.atPoint (st.1-a)*Q.atPoint (st.2-b) else 0) =
      (P.convolve Q.reflect).mass (t-(a-b)) := by
  classical
  rw [Finset.sum_product,← pair_difference_mass]
  have hmap (s : ℤ) :
      (∑ u∈T, if s-u=t then P.atPoint (s-a)*Q.atPoint (u-b) else 0) =
      P.atPoint (s-a) * (∑ u∈T, Q.atPoint (u-b)*(if s-u=t then (1:ℝ) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  simp only [hmap]
  rw [sum_shifted_atPoint P S a _ hS, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_shifted_atPoint Q T b _ hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h : (a+x)-(b+y)=t ↔ x-y=t-(a-b) := by omega
  simp only [h]
  split_ifs <;> ring

/-- Unnormalized probability of a prescribed conditional difference:
the two conditioning masses cancel the two row denominators. -/
theorem conditional_difference_weighted (X Y P Q : IntegerLaw) (s t u : ℤ) :
    ((X.convolve P).mass s*(Y.convolve Q).mass t) *
      (X.conditionalLaw P s |>.convolve (Y.conditionalLaw Q t).reflect).mass u =
    ∑ ab∈X.support ×ˢ Y.support,
      if ab.1-ab.2=u then (X.mass ab.1*Y.mass ab.2)*
        (P.atPoint (s-ab.1)*Q.atPoint (t-ab.2)) else 0 := by
  classical
  rw [← pair_difference_mass (X.conditionalLaw P s) (Y.conditionalLaw Q t) u,Finset.mul_sum]
  change (∑ ab∈X.support ×ˢ Y.support,
      ((X.convolve P).mass s*(Y.convolve Q).mass t) *
      (if ab.1-ab.2=u then (X.conditionalLaw P s).mass ab.1*(Y.conditionalLaw Q t).mass ab.2 else 0))=_
  apply Finset.sum_congr rfl
  intro ab hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  split_ifs
  · calc
      _ = ((X.convolve P).mass s*(X.conditionalLaw P s).mass ab.1) *
            ((Y.convolve Q).mass t*(Y.conditionalLaw Q t).mass ab.2) := by ring
      _ = _ := by rw [conditionalLaw_mass_times X P s ha,conditionalLaw_mass_times Y Q t hb]; ring
  · simp

end IntegerLaw
end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ConditionalDifferenceKernel
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

/-- Four independent summands grouped in two different ways. If
U=X−Y, V=P−Q and S=X+P, T=Y+Q, then the unnormalized conditional mass
of U=u above S−T=w is exactly p_U(u)p_V(w−u). This is the key finite-joint
identity for the entropic-distance recursion (78). -/
theorem paired_sums_conditioned_diff_joint (X Y P Q : IntegerLaw) (w u : ℤ) :
    (∑ st ∈ (X.convolve P).support ×ˢ (Y.convolve Q).support,
      if st.1-st.2=w then ((X.convolve P).mass st.1*(Y.convolve Q).mass st.2) *
        ((X.conditionalLaw P st.1).convolve (Y.conditionalLaw Q st.2).reflect).mass u else 0) =
      (X.convolve Y.reflect).mass u*(P.convolve Q.reflect).mass (w-u) := by
  classical
  let ST := (X.convolve P).support ×ˢ (Y.convolve Q).support
  let AB := X.support ×ˢ Y.support
  let k (ab : ℤ×ℤ) (st : ℤ×ℤ) := (X.mass ab.1*Y.mass ab.2)*
    (P.atPoint (st.1-ab.1)*Q.atPoint (st.2-ab.2))
  change (∑ st∈ST, if st.1-st.2=w then ((X.convolve P).mass st.1*(Y.convolve Q).mass st.2) *
        ((X.conditionalLaw P st.1).convolve (Y.conditionalLaw Q st.2).reflect).mass u else 0)=_
  calc
    _ = ∑ st∈ST, ∑ ab∈AB,
        if st.1-st.2=w then (if ab.1-ab.2=u then k ab st else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro st _
      by_cases ht : st.1-st.2=w
      · simpa only [if_pos ht,k,AB] using conditional_difference_weighted X Y P Q st.1 st.2 u
      · simp [ht]
    _ = ∑ ab∈AB, ∑ st∈ST,
        if st.1-st.2=w then (if ab.1-ab.2=u then k ab st else 0) else 0 := Finset.sum_comm
    _ = ∑ ab∈AB,
        if ab.1-ab.2=u then (X.mass ab.1*Y.mass ab.2)*(P.convolve Q.reflect).mass (w-u) else 0 := by
      apply Finset.sum_congr rfl
      intro ab hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      by_cases h : ab.1-ab.2=u
      · simp only [if_pos h]
        calc
          _ = (X.mass ab.1*Y.mass ab.2) * ∑ st∈ST, if st.1-st.2=w then
              P.atPoint (st.1-ab.1)*Q.atPoint (st.2-ab.2) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro st _
            by_cases hst : st.1-st.2=w <;> simp [k,hst]
          _ = _ := by
            rw [shifted_pair_difference_mass P Q _ _ _ _ w
              (shift_support_in_convolve X P ha) (shift_support_in_convolve Y Q hb),h]
      · simp [h]
    _ = _ := by
      rw [← pair_difference_mass X Y u,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ab _
      split_ifs <;> simp_all

end IntegerLaw
end GoldbachWork

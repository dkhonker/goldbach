import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FourLawDifferenceIdentity
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawAlgebra
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyConditioning
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ConditionalPenaltyRise
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawMinimizer
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

private theorem conv_difference_shuffle (X Y P Q : IntegerLaw) :
    (X.convolve P).convolve (Y.convolve Q).reflect =
      (X.convolve Y.reflect).convolve (P.convolve Q.reflect) := by
  rw [reflect_convolve]
  haveI : Std.Associative convolve := ⟨convolve_assoc⟩
  haveI : Std.Commutative convolve := ⟨convolve_comm⟩
  ac_rfl

noncomputable def pairWeight (S T : IntegerLaw) (st : ℤ×ℤ) : ℝ :=
  S.mass st.1*T.mass st.2

theorem pairWeight_total (S T : IntegerLaw) :
    ∑ st∈S.support ×ˢ T.support, pairWeight S T st=1 := by
  simp only [pairWeight, Finset.sum_product,← Finset.mul_sum,T.total,mul_one,S.total]

/-- Average entropic distance of the two conditional first summands
after conditioning on their separate independent sums. -/
noncomputable def conditionedDistance (X Y P Q : IntegerLaw) : ℝ :=
  ∑ st∈(X.convolve P).support ×ˢ (Y.convolve Q).support,
    pairWeight (X.convolve P) (Y.convolve Q) st *
      (X.conditionalLaw P st.1).distance (Y.conditionalLaw Q st.2)

/-- The chain-rule half of the recurrence (78) for actual finite integer
laws. Coarsening (S,T) to S−T raises the conditional entropy. -/
theorem conditioned_distance_chain (X Y P Q : IntegerLaw) :
    (X.convolve P).distance (Y.convolve Q)+conditionedDistance X Y P Q ≤
      X.distance Y+P.distance Q := by
  classical
  let S := X.convolve P
  let T := Y.convolve Q
  let U := X.convolve Y.reflect
  let V := P.convolve Q.reflect
  let W := U.convolve V
  let ST := S.support ×ˢ T.support
  let w := pairWeight S T
  let diff (st : ℤ×ℤ) := st.1-st.2
  let Xc (s : ℤ) := X.conditionalLaw P s
  let Yc (t : ℤ) := Y.conditionalLaw Q t
  let rowLaw (st : ℤ×ℤ) := (Xc st.1).convolve (Yc st.2).reflect
  let row st := (rowLaw st).mass
  have hW : S.convolve T.reflect=W := conv_difference_shuffle X Y P Q
  have hrowSupp (st : ℤ×ℤ) : (rowLaw st).support=U.support := rfl
  have hf (st : ℤ×ℤ) (hst : st∈ST) : diff st∈W.support := by
    rw [←hW,convolve_support]
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    exact Finset.mem_add.mpr ⟨st.1,hs,-st.2,Finset.mem_image.mpr ⟨st.2,ht,rfl⟩,rfl⟩
  have hw : ∀ st∈ST, 0≤w st := by
    intro st hst
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    exact mul_nonneg (S.nonneg _ hs) (T.nonneg _ ht)
  have hq : ∀ st∈ST, ∀ u∈U.support, 0≤row st u :=
    fun st _ u hu => (rowLaw st).nonneg u ((hrowSupp st).symm ▸ hu)
  have hcond := finite_entropy_conditioning_partition ST U.support W.support diff hf w row hw hq
  dsimp only at hcond
  have hg (k : ℤ) : (∑ st∈ST.filter (fun st => diff st=k), w st) = W.mass k := by
    rw [← hW,Finset.sum_filter]
    exact pair_difference_mass S T k
  have hj (k u : ℤ) : (∑ st∈ST.filter (fun st => diff st=k), w st*row st u) =
      U.mass u*V.atPoint (k-u) := by
    rw [convolve_atPoint_eq_mass,Finset.sum_filter]
    exact paired_sums_conditioned_diff_joint X Y P Q k u
  have hmix (k : ℤ) :
      (fun u => ∑ st∈ST.filter (fun st => diff st=k), (w st/W.mass k)*row st u) =
      U.condFirst V k := by
    funext u
    unfold condFirst
    rw [←hj, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro st _
    ring
  have hcond' : (∑ st∈ST, w st*(rowLaw st).entropy)≤conditionalSumEntropy U V := by
    unfold conditionalSumEntropy
    simp only [hg,hmix] at hcond
    simpa only [entropy,finiteEntropy,row,hrowSupp] using hcond
  have hSum := condFirst_entropy_chain U V
  have hS := condFirst_entropy_chain X P
  have hT := condFirst_entropy_chain Y Q
  have hXavg : (∑ st∈ST, w st*(Xc st.1).entropy)=conditionalSumEntropy X P := by
    change (∑ st∈S.support ×ˢ T.support, (S.mass st.1*T.mass st.2)*(Xc st.1).entropy)=_
    rw [Finset.sum_product]
    calc
      _ = ∑ s∈S.support, (S.mass s*(Xc s).entropy) * ∑ t∈T.support, T.mass t := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [T.total]; simp only [mul_one]; exact conditionalLaw_entropy_mean X P
  have hYavg : (∑ st∈ST, w st*(Yc st.2).entropy)=conditionalSumEntropy Y Q := by
    change (∑ st∈S.support ×ˢ T.support, (S.mass st.1*T.mass st.2)*(Yc st.2).entropy)=_
    rw [Finset.sum_product_right]
    calc
      _ = ∑ t∈T.support, (T.mass t*(Yc t).entropy) * ∑ s∈S.support, S.mass s := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [S.total]; simp only [mul_one]; exact conditionalLaw_entropy_mean Y Q
  have hdAvg : conditionedDistance X Y P Q =
      (∑ st∈ST, w st*(rowLaw st).entropy) -
        (conditionalSumEntropy X P + conditionalSumEntropy Y Q)/2 := by
    unfold conditionedDistance
    change (∑ st∈ST, w st*(Xc st.1).distance (Yc st.2))=_
    simp only [distance,mul_sub,Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ st∈ST, (w st*(Xc st.1).entropy+w st*(Yc st.2).entropy)/2 := by
        apply Finset.sum_congr rfl
        intro st _
        ring
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,hXavg,hYavg]
  rw [hdAvg,distance,hW]
  change W.entropy - (S.entropy+T.entropy)/2 +
    ((∑ st∈ST, w st*(rowLaw st).entropy) -
      (conditionalSumEntropy X P+conditionalSumEntropy Y Q)/2) ≤
    (U.entropy-(X.entropy+Y.entropy)/2)+(V.entropy-(P.entropy+Q.entropy)/2)
  linarith only [hcond',hSum,hS,hT]

end IntegerLaw
end GoldbachWork

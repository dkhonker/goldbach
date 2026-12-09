import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.DifferenceJointTable
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyConditioning
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyJoint
import Mathlib.Algebra.BigOperators.Field
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

private theorem outer_difference_fiber_weight (X Z : IntegerLaw) (t : ℤ) (f : ℤ→ℝ) :
    (∑ ac∈(X.support.product Z.support).filter (fun ac => ac.1-ac.2=t),
      (X.mass ac.1*Z.mass ac.2)*f ac.1) =
      ∑ a∈X.support, (X.mass a*Z.atPoint (a-t))*f a := by
  classical
  rw [Finset.sum_filter]
  change (∑ ac∈X.support ×ˢ Z.support, if ac.1-ac.2=t then
    (X.mass ac.1*Z.mass ac.2)*f ac.1 else 0)=_
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  simp only [show ∀ c : ℤ, a-c=t ↔ c=a-t by intro c; omega, Finset.sum_ite_eq']
  unfold atPoint
  split_ifs <;> ring

theorem outer_difference_conditional_entropy_ge_middle (X Y Z : IntegerLaw) :
    Y.entropy ≤ ∑ t∈(X.convolve Z.reflect).support,
      (X.convolve Z.reflect).mass t *
      finiteEntropy (X.convolve Y.reflect).support
        (jointConditional (X.convolve Y.reflect).support (outerDiffJoint X Y Z) t) := by
  let P := X.support.product Z.support
  let U := (X.convolve Y.reflect).support
  let T := (X.convolve Z.reflect).support
  let w (ac : ℤ×ℤ) := X.mass ac.1*Z.mass ac.2
  let row (ac : ℤ×ℤ) (u : ℤ) := Y.atPoint (ac.1-u)
  let f (ac : ℤ×ℤ) := ac.1-ac.2
  have hf (ac : ℤ×ℤ) (hac : ac∈P) : f ac∈T := by
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac
    rw [show T=X.support+Z.reflect.support by exact convolve_support _ _]
    exact Finset.mem_add.mpr ⟨ac.1,ha,-ac.2,Finset.mem_image.mpr ⟨ac.2,hc,rfl⟩,rfl⟩
  have hw : ∀ ac∈P, 0≤w ac := by
    intro ac hac
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac
    exact mul_nonneg (X.nonneg _ ha) (Z.nonneg _ hc)
  have hq : ∀ ac∈P, ∀ u∈U, 0≤row ac u :=
    fun ac _ u _ => Y.atPoint_nonneg (ac.1-u)
  have hc := finite_entropy_conditioning_partition P U T f hf w row hw hq
  dsimp only at hc
  have hws (t : ℤ) : (∑ ac∈P.filter (fun ac => f ac=t), w ac) = (X.convolve Z.reflect).mass t := by
    have h := outer_difference_fiber_weight X Z t (fun _ => 1)
    simpa only [P,f,w,mul_one,difference_mass_left] using h
  have hmass (t u : ℤ) :
      (∑ ac∈P.filter (fun ac => f ac=t), w ac*row ac u) = outerDiffJoint X Y Z t u := by
    exact outer_difference_fiber_weight X Z t (fun a => Y.atPoint (a-u))
  have hM : jointMarginal U (outerDiffJoint X Y Z) = (X.convolve Z.reflect).mass :=
    funext (outerDiffJoint_first X Y Z)
  have hqmix (t : ℤ) : (fun u => ∑ ac∈P.filter (fun ac => f ac=t),
      (w ac/(∑ i∈P.filter (fun i => f i=t), w i))*row ac u) =
        jointConditional U (outerDiffJoint X Y Z) t := by
    funext u
    unfold jointConditional
    rw [hM,hws, ← hmass]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ac _
    ring
  have hw1 : ∑ ac∈P, w ac=1 := by
    change (∑ ac∈X.support ×ˢ Z.support, X.mass ac.1*Z.mass ac.2)=1
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum,Z.total,X.total,mul_one]
  have he : (∑ ac∈P, w ac*finiteEntropy U (row ac))=Y.entropy := by
    rw [Finset.sum_congr rfl (fun ac hac => by
      rw [show finiteEntropy U (row ac)=Y.entropy from
        row_difference_entropy X Y ac.1 (Finset.mem_product.mp hac).1])]
    rw [← Finset.sum_mul,hw1,one_mul]
  have hqmix' (t : ℤ) : (fun u => ∑ ac∈P.filter (fun ac => f ac=t),
      (w ac/((X.convolve Z.reflect).mass t))*row ac u) =
        jointConditional U (outerDiffJoint X Y Z) t := by
    simpa only [hws] using hqmix t
  simpa only [he,hws,hqmix',T,U] using hc

/-- Actual entropy triangle inequality for independent integer laws,
deduced from the jointly recoded difference table. -/
theorem entropy_ruzsa_triangle (X Y Z : IntegerLaw) :
    (X.convolve Z.reflect).entropy ≤
      (X.convolve Y.reflect).entropy+(Y.convolve Z.reflect).entropy-Y.entropy := by
  let U := (X.convolve Y.reflect).support
  let V := (Y.convolve Z.reflect).support
  let T := (X.convolve Z.reflect).support
  let D := outerDiffJoint X Y Z
  let J (u v : ℤ) := D (u+v) u
  have hnorm : ∑ u∈U, ∑ v∈V, J u v=1 := by
    rw [Finset.sum_congr rfl (fun u _ => outerDiffJoint_marginal_U X Y Z u)]
    exact (X.convolve Y.reflect).total
  have hsub := joint_entropy_subadditivity U V J (fun u _ v _ => outerDiffJoint_nonneg X Y Z _ _) hnorm
  have hEq :
      (∑ u∈U, ∑ v∈V, Real.negMulLog (J u v)) =
      ∑ t∈T, ∑ u∈U, Real.negMulLog (D t u) := by
    rw [Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl (fun u _ => outerDiffJoint_recode X Y Z u _ Real.negMulLog_zero)
  have hM : jointMarginal U D=(X.convolve Z.reflect).mass := funext (outerDiffJoint_first X Y Z)
  have hc := finite_entropy_chain T U D (fun t _ u _ => outerDiffJoint_nonneg X Y Z t u)
  rw [hM] at hc
  rw [hEq,hc] at hsub
  have hcol : (fun v => ∑ u∈U, J u v)=(Y.convolve Z.reflect).mass :=
    funext (outerDiffJoint_marginal_V X Y Z)
  have hrow : jointMarginal V J=(X.convolve Y.reflect).mass :=
    funext (outerDiffJoint_marginal_U X Y Z)
  rw [hcol,hrow] at hsub
  have hcond := outer_difference_conditional_entropy_ge_middle X Y Z
  change (X.convolve Z.reflect).entropy+
      (∑ t∈T, (X.convolve Z.reflect).mass t*finiteEntropy U (jointConditional U D t))≤
        (X.convolve Y.reflect).entropy+(Y.convolve Z.reflect).entropy at hsub
  linarith only [hsub,hcond]

end IntegerLaw
end GoldbachWork

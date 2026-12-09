import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyMinimizer
namespace GoldbachWork
open scoped BigOperators

/-- The average increase in the fixed-uniform entropic distance penalty
under conditioning is at most half the lost conditional entropy. This is
the variational penalty term in (78), with exact constant 1/2. -/
theorem entropic_penalty_mixture_bound {ι κ A : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (I : Finset A) (w : A→ℝ) (p : A→ι→ℝ) (u : ι→ℝ) (diff : ι→ι→κ)
    (hw : ∀ a∈I, 0≤w a) (hw1 : ∑ a∈I, w a=1)
    (hp : ∀ a∈I, ∀ i, 0≤p a i) (hu : ∀ i, 0≤u i) :
    let mix := fun i => ∑ a∈I, w a*p a i
    (∑ a∈I, w a*tableDistance diff (p a) u) ≤
      tableDistance diff mix u + (tableEntropy mix - ∑ a∈I, w a*tableEntropy (p a))/2 := by
  intro mix
  have heq (z : κ) : pairPush diff mix u z = ∑ a∈I, w a*pairPush diff (p a) u z := by
    unfold pairPush
    change (∑ ij∈Finset.univ.filter (fun ij : ι×ι => diff ij.1 ij.2=z),
      (∑ a∈I, w a*p a ij.1)*u ij.2) =
      ∑ a∈I, w a*∑ ij∈Finset.univ.filter (fun ij : ι×ι => diff ij.1 ij.2=z),
        p a ij.1*u ij.2
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hc := finite_entropy_mixture I (Finset.univ : Finset κ) w (fun a => pairPush diff (p a) u)
    hw hw1 (fun a ha z _ => Finset.sum_nonneg (fun ij _ => mul_nonneg (hp a ha _) (hu _)))
  have h :=
    show (∑ a∈I, w a*tableEntropy (pairPush diff (p a) u)) ≤
      tableEntropy (pairPush diff mix u) from by
        simpa only [tableEntropy,finiteEntropy,heq] using hc
  have halg :
      (∑ a∈I, w a*tableDistance diff (p a) u) =
      (∑ a∈I, w a*tableEntropy (pairPush diff (p a) u)) -
        ((∑ a∈I, w a*tableEntropy (p a))+tableEntropy u)/2 := by
    simp only [tableDistance,mul_sub,Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ a∈I, (w a*tableEntropy (p a)+w a*tableEntropy u)/2 := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib, ← Finset.sum_mul,hw1,one_mul]
  rw [halg,tableDistance]
  linarith only [h]

/-- Average a minimum inequality over the conditional laws. This isolates
the step with the exact local penalty increase for (78). -/
theorem minimum_average_distance_lower {A : Type} (I : Finset A)
    (w d p : A→ℝ) (d0 p0 lambda rise : ℝ)
    (hw : ∀ a∈I, 0≤w a) (hw1 : ∑ a∈I, w a=1) (hl : 0≤lambda)
    (hmin : ∀ a∈I, d0+lambda*p0≤d a+lambda*p a)
    (hpen : (∑ a∈I, w a*p a)≤p0+rise) :
    d0-lambda*rise≤∑ a∈I, w a*d a := by
  have h := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hmin a ha) (hw a ha))
  have hlhs : (∑ a∈I, w a*(d0+lambda*p0)) = d0+lambda*p0 := by rw [← Finset.sum_mul,hw1,one_mul]
  have hrhs : (∑ a∈I, w a*(d a+lambda*p a)) = (∑ a∈I, w a*d a)+lambda*(∑ a∈I, w a*p a) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hlhs,hrhs] at h
  have hp := mul_le_mul_of_nonneg_left hpen hl
  linarith only [h,hp]

end GoldbachWork

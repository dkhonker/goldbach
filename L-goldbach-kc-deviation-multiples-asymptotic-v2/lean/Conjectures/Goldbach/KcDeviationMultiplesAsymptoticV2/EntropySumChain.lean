import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
import Mathlib.Algebra.Order.Ring.Int
namespace GoldbachWork
open scoped BigOperators

/-- Chain identity for two independent finite integer-valued laws:
H(X)+H(Y)=H(X+Y)+H(X | X+Y). The conditional law is expressed explicitly
by the product of masses divided by the sum marginal. -/
theorem independent_sum_entropy_chain
    (S T U : Finset ℤ) (p q : ℤ → ℝ)
    (hU : ∀ x∈S, ∀ y∈T, x+y∈U)
    (hp0 : ∀ x∈S, 0≤p x) (hq0 : ∀ y∈T, 0≤q y)
    (hp1 : ∑ x∈S, p x=1) (hq1 : ∑ y∈T, q y=1) :
    let m := fun z x => if z-x∈T then p x*q (z-x) else 0
    finiteEntropy S p + finiteEntropy T q =
      finiteEntropy U (jointMarginal S m) +
        ∑ z∈U, jointMarginal S m z * finiteEntropy S (jointConditional S m z) := by
  intro m
  have hprod :
      (∑ x∈S, ∑ y∈T, Real.negMulLog (p x*q y)) =
        finiteEntropy S p+finiteEntropy T q := by
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
    change (∑ x∈S, ∑ y∈T, q y * Real.negMulLog (p x)) +
      (∑ x∈S, ∑ y∈T, p x * Real.negMulLog (q y)) =
        finiteEntropy S p+finiteEntropy T q
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hq1, hp1, one_mul, finiteEntropy]
  have hcoords :
      (∑ x∈S, ∑ y∈T, Real.negMulLog (p x*q y)) =
        ∑ z∈U, ∑ x∈S, Real.negMulLog (m z x) := by
    rw [Finset.sum_comm (s := U)]
    apply Finset.sum_congr rfl
    intro x hx
    let φ : ℤ → ℤ := fun y => x+y
    have hφ : T.image φ ⊆ U := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact hU x hx y hy
    calc
      _ = ∑ z∈T.image φ, Real.negMulLog (m z x) := by
        rw [Finset.sum_image (fun a _ b _ hab => by dsimp [φ] at hab; omega)]
        apply Finset.sum_congr rfl
        intro y hy
        have hyx : φ y-x=y := by dsimp [φ]; omega
        simp only [m,hyx,if_pos hy]
      _ = _ := Finset.sum_subset hφ (fun z hz hnot => by
        have hz' : z-x∉T := fun h =>
          hnot (Finset.mem_image.mpr ⟨z-x,h,by dsimp [φ]; omega⟩)
        simp only [m,if_neg hz',Real.negMulLog_zero] )
  rw [← hprod,hcoords]
  exact finite_entropy_chain U S m (fun z _ x hx => by
    dsimp [m]
    split_ifs with h
    · exact mul_nonneg (hp0 x hx) (hq0 _ h)
    · exact le_refl _)

end GoldbachWork

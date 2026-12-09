import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
import Mathlib.Algebra.Order.Ring.Int
namespace GoldbachWork
open scoped BigOperators

/-- A relabeling of a law by translation preserves finite entropy, even
when the destination includes extra zero atoms. -/
theorem entropy_translated_law (s t : Finset ℤ) (d : ℤ) (p : ℤ → ℝ)
    (hst : s.image (fun x => x+d) ⊆ t) :
    finiteEntropy t (fun y => if y-d∈s then p (y-d) else 0) = finiteEntropy s p := by
  unfold finiteEntropy
  let φ : ℤ → ℤ := fun z => z+d
  calc
    _ = ∑ y∈s.image φ, Real.negMulLog (if y-d∈s then p (y-d) else 0) := by
      symm
      refine Finset.sum_subset hst (fun y hyt hnot => ?_)
      have hy : y-d ∉ s := fun hmem =>
        hnot (Finset.mem_image.mpr ⟨y-d,hmem,by dsimp [φ]; omega⟩)
      simp [hy]
    _ = _ := by
      rw [Finset.sum_image (fun a _ b _ hab => by dsimp [φ] at hab; omega)]
      apply Finset.sum_congr rfl
      intro y hy
      change Real.negMulLog (if y+d-d∈s then p (y+d-d) else 0) = _
      simp [hy]

/-- Convolution with an independent law cannot reduce entropy: each
conditional row is a translate of the same law and concavity supplies
the unconditional inequality. -/
theorem entropy_mixture_of_translations {ι : Type}
    (I : Finset ι) (s t : Finset ℤ) (p : ℤ → ℝ) (d : ι → ℤ) (w : ι → ℝ)
    (hp : ∀ x∈s, 0≤p x) (hw : ∀ i∈I, 0≤w i) (hw1 : ∑ i∈I, w i=1)
    (hcover : ∀ i∈I, s.image (fun x => x+d i) ⊆ t) :
    finiteEntropy s p ≤ finiteEntropy t
      (fun y => ∑ i∈I, w i*(if y-d i∈s then p (y-d i) else 0)) := by
  let rows (i : ι) (y : ℤ) := if y-d i∈s then p (y-d i) else 0
  have h0 : ∀ i∈I, ∀ y∈t, 0≤rows i y := by
    intro i _ y _
    dsimp [rows]
    split_ifs with hy
    · exact hp _ hy
    · exact le_refl _
  have hm := finite_entropy_mixture I t w rows hw hw1 h0
  calc
    _ = ∑ i∈I, w i*finiteEntropy t (rows i) := by
      rw [← one_mul (finiteEntropy s p), ← hw1, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [entropy_translated_law s t (d i) p (hcover i hi)]
    _ ≤ _ := hm

end GoldbachWork

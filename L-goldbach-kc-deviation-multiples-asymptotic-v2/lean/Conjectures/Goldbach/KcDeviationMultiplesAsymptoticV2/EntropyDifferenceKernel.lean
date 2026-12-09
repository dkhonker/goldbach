import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawConditionalSum
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDistance
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyTranslations
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

theorem reflect_atPoint (Z : IntegerLaw) (z : ℤ) : Z.reflect.atPoint z=Z.atPoint (-z) := by
  classical
  have hz : z∈Z.reflect.support ↔ -z∈Z.support := by
    change z∈Z.support.image (fun x => -x) ↔ _
    constructor
    · intro hz'
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz'
      rw [← he,neg_neg]
      exact ha
    · intro h
      exact Finset.mem_image.mpr ⟨-z,h,neg_neg _⟩
  unfold atPoint
  simp only [hz] <;> rfl

theorem difference_mass_left (X Y : IntegerLaw) (u : ℤ) :
    (X.convolve Y.reflect).mass u = ∑ x∈X.support, X.mass x*Y.atPoint (x-u) := by
  rw [convolve_mass_left]
  apply Finset.sum_congr rfl
  intro x _
  rw [reflect_atPoint,neg_sub]

theorem difference_mass_right (Y Z : IntegerLaw) (v : ℤ) :
    (Y.convolve Z.reflect).mass v = ∑ z∈Z.support, Z.mass z*Y.atPoint (v+z) := by
  rw [convolve_mass_right]
  change (∑ z∈Z.support.image (fun x => -x), Z.mass (-z)*Y.atPoint (v-z))=_
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  simp only [neg_neg,sub_neg_eq_add]

/-- Conditional on the outer variables' values, the first difference
has the law of a translate of the reflection of the middle variable. -/
theorem row_difference_entropy (X Y : IntegerLaw) (a : ℤ) (ha : a∈X.support) :
    finiteEntropy (X.convolve Y.reflect).support (fun u => Y.atPoint (a-u))=Y.entropy := by
  have hcov : Y.reflect.support.image (fun y => y+a) ⊆ (X.convolve Y.reflect).support := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    rw [convolve_support]
    exact Finset.mem_add.mpr ⟨a,ha,y,hy,add_comm _ _⟩
  have h := entropy_translated_law Y.reflect.support (X.convolve Y.reflect).support a Y.reflect.mass hcov
  have he : (fun u => Y.atPoint (a-u)) = (fun u => if u-a∈Y.reflect.support
    then Y.reflect.mass (u-a) else 0) := by
    funext u
    have h' := (reflect_atPoint Y (u-a)).symm
    rw [neg_sub] at h'
    exact h'
  rw [he,h]
  exact entropy_reflect Y

theorem row_difference_mass (X Y : IntegerLaw) (a : ℤ) (ha : a∈X.support) :
    (∑ u∈(X.convolve Y.reflect).support, Y.atPoint (a-u))=1 := by
  let R := Y.reflect.support.image (fun y => y+a)
  have hR : R ⊆ (X.convolve Y.reflect).support := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    rw [convolve_support]
    exact Finset.mem_add.mpr ⟨a,ha,y,hy,add_comm _ _⟩
  have he (z : ℤ) : Y.atPoint (a-z)=Y.reflect.atPoint (z-a) := by
    rw [reflect_atPoint,neg_sub]
  calc
    _ = ∑ u∈R, Y.atPoint (a-u) := by
      symm
      apply Finset.sum_subset hR
      intro u _ hu
      rw [he]
      have hn : u-a∉Y.reflect.support := fun h =>
        hu (Finset.mem_image.mpr ⟨u-a,h,by omega⟩)
      simp [atPoint,hn]
    _ = ∑ y∈Y.reflect.support, Y.reflect.mass y := by
      dsimp [R]
      rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      apply Finset.sum_congr rfl
      intro y hy
      rw [he,add_sub_cancel_right]
      simp [atPoint,hy]
    _ = _ := Y.reflect.total

end IntegerLaw
end GoldbachWork

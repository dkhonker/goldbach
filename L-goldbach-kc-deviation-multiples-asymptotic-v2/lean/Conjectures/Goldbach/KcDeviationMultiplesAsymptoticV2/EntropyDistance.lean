import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerProbabilityLaw
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropySubsetSize
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

noncomputable def reflect (X : IntegerLaw) : IntegerLaw where
  support := X.support.image (fun z => -z)
  mass := fun z => X.mass (-z)
  nonneg := by
    intro z hz
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
    rw [← he, neg_neg]
    exact X.nonneg a ha
  total := by
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    simpa only [neg_neg] using X.total

theorem entropy_reflect (X : IntegerLaw) : X.reflect.entropy = X.entropy := by
  unfold entropy reflect
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  simp only [neg_neg]

theorem convolve_support_comm (X Y : IntegerLaw) :
    (X.convolve Y).support=(Y.convolve X).support := by
  ext z
  change (z∈(X.support.product Y.support).image (fun ij => ij.1+ij.2)) ↔
    z∈(Y.support.product X.support).image (fun ij => ij.1+ij.2)
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hb,ha⟩,(add_comm _ _).trans he⟩
  · intro hz
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hb,ha⟩,(add_comm _ _).trans he⟩

theorem convolve_mass_comm (X Y : IntegerLaw) (z : ℤ) :
    (X.convolve Y).mass z=(Y.convolve X).mass z := by
  classical
  unfold convolve
  dsimp only
  rw [Finset.sum_filter,Finset.sum_filter]
  change (∑ ij ∈ X.support ×ˢ Y.support, if ij.1+ij.2=z then X.mass ij.1*Y.mass ij.2 else 0) =
    ∑ ij ∈ Y.support ×ˢ X.support, if ij.1+ij.2=z then Y.mass ij.1*X.mass ij.2 else 0
  rw [Finset.sum_product,Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_comm i j,mul_comm (X.mass i) (Y.mass j)]

theorem entropy_convolve_comm (X Y : IntegerLaw) :
    (X.convolve Y).entropy=(Y.convolve X).entropy := by
  unfold entropy
  rw [convolve_support_comm]
  exact Finset.sum_congr rfl fun z _ => by rw [convolve_mass_comm]

noncomputable def distance (X Y : IntegerLaw) : ℝ :=
  (X.convolve Y.reflect).entropy - (X.entropy+Y.entropy)/2

/-- The entropic Ruzsa distance is nonnegative by entropy growth on
convolution with either independent summand. -/
theorem distance_nonneg (X Y : IntegerLaw) : 0≤X.distance Y := by
  have hx := X.entropy_le_convolve_right Y.reflect
  have hy := Y.reflect.entropy_le_convolve_right X
  rw [entropy_reflect,entropy_convolve_comm Y.reflect X] at hy
  unfold distance
  linarith only [hx,hy]

theorem entropy_uniform (A : Finset ℤ) (hA : A.Nonempty) :
    (uniform A hA).entropy = Real.log (A.card:ℝ) := by
  have hn : (0:ℝ)<A.card := Nat.cast_pos.mpr hA.card_pos
  unfold entropy uniform
  dsimp only
  rw [Finset.sum_const,nsmul_eq_mul,Real.negMulLog,one_div,Real.log_inv]
  field_simp [hn.ne']
  <;> ring

/-- The exact lower entropy bound for a law near the uniform law,
feeding the narrow-set cardinal lower bound. -/
theorem entropy_lower_from_uniform_distance (X : IntegerLaw) (A : Finset ℤ) (hA : A.Nonempty) :
    Real.log (A.card:ℝ)-2*X.distance (uniform A hA)≤X.entropy := by
  have h := (uniform A hA).reflect.entropy_le_convolve_right X
  rw [entropy_reflect,entropy_uniform,entropy_convolve_comm (uniform A hA).reflect X] at h
  unfold distance
  rw [entropy_uniform]
  linarith only [h]

end IntegerLaw
end GoldbachWork

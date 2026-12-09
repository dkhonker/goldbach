import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDifferenceKernel
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

noncomputable def outerDiffJoint (X Y Z : IntegerLaw) (w u : ℤ) : ℝ :=
  ∑ a∈X.support, X.mass a*Z.atPoint (a-w)*Y.atPoint (a-u)

theorem outerDiffJoint_nonneg (X Y Z : IntegerLaw) (w u : ℤ) :
    0≤outerDiffJoint X Y Z w u :=
  Finset.sum_nonneg (fun a ha => mul_nonneg
    (mul_nonneg (X.nonneg a ha) (Z.atPoint_nonneg _)) (Y.atPoint_nonneg _))

private theorem sub_in_support (X Y : IntegerLaw) {a b : ℤ}
    (ha : a∈X.support) (hb : b∈Y.support) : a-b∈(X.convolve Y.reflect).support := by
  rw [convolve_support]
  exact Finset.mem_add.mpr ⟨a,ha,-b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,rfl⟩

theorem outerDiffJoint_zero_outside_first (X Y Z : IntegerLaw) (w u : ℤ)
    (hw : w∉(X.convolve Z.reflect).support) : outerDiffJoint X Y Z w u=0 := by
  unfold outerDiffJoint
  apply Finset.sum_eq_zero
  intro a ha
  have h : a-w∉Z.support := fun hz => hw (by
    have hh := sub_in_support X Z ha hz
    rwa [show a-(a-w)=w by omega] at hh)
  simp [atPoint,h]

theorem outerDiffJoint_zero_outside_second_difference (X Y Z : IntegerLaw)
    (w u : ℤ) (hv : w-u∉(Y.convolve Z.reflect).support) : outerDiffJoint X Y Z w u=0 := by
  unfold outerDiffJoint
  apply Finset.sum_eq_zero
  intro a _
  by_cases hu : a-u∈Y.support
  · have hw : a-w∉Z.support := fun hz => hv (by
      have hh := sub_in_support Y Z hu hz
      rwa [show (a-u)-(a-w)=w-u by omega] at hh)
    simp [atPoint,hw]
  · simp [atPoint,hu]

/-- Marginal of the outer difference, obtained by summing over the first
difference and using normalization of each translated row. -/
theorem outerDiffJoint_first (X Y Z : IntegerLaw) (w : ℤ) :
    (∑ u∈(X.convolve Y.reflect).support, outerDiffJoint X Y Z w u) =
      (X.convolve Z.reflect).mass w := by
  unfold outerDiffJoint
  rw [Finset.sum_comm,difference_mass_left]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum,row_difference_mass X Y a ha,mul_one]

private theorem outerDiffJoint_sum_w (X Y Z : IntegerLaw) (u : ℤ) :
    (∑ w∈(X.convolve Z.reflect).support, outerDiffJoint X Y Z w u) =
      (X.convolve Y.reflect).mass u := by
  unfold outerDiffJoint
  rw [Finset.sum_comm,difference_mass_left]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ∑ w∈(X.convolve Z.reflect).support,
          (X.mass a*Y.atPoint (a-u))*Z.atPoint (a-w) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [← Finset.mul_sum,row_difference_mass X Z a ha,mul_one]

private theorem sum_same_if_zero_outside {α : Type} [DecidableEq α] (A B : Finset α) (f : α→ℝ)
    (hA : ∀ i∈A, i∉B → f i=0) (hB : ∀ i∈B, i∉A→f i=0) :
    (∑ i∈A, f i)=∑ i∈B, f i := by
  calc
    _ = ∑ i∈A∩B, f i := by
      symm
      exact Finset.sum_subset Finset.inter_subset_left (fun i hi hn =>
        hA i hi (fun h => hn (Finset.mem_inter.2 ⟨hi,h⟩)))
    _ = _ :=
      Finset.sum_subset Finset.inter_subset_right (fun i hi hn =>
        hB i hi (fun h => hn (Finset.mem_inter.2 ⟨h,hi⟩)))

/-- Recoding (U,V) as (U+V,U) preserves sums of any transform vanishing
at zero, notably the entropy atom transform. -/
theorem outerDiffJoint_recode (X Y Z : IntegerLaw) (u : ℤ)
    (f : ℝ→ℝ) (hf : f 0=0) :
    (∑ v∈(Y.convolve Z.reflect).support, f (outerDiffJoint X Y Z (u+v) u)) =
      ∑ w∈(X.convolve Z.reflect).support, f (outerDiffJoint X Y Z w u) := by
  classical
  let V := (Y.convolve Z.reflect).support
  let T := (X.convolve Z.reflect).support
  let Uplus := V.image (fun v => u+v)
  have htrans : (∑ v∈V, f (outerDiffJoint X Y Z (u+v) u)) =
      ∑ w∈Uplus, f (outerDiffJoint X Y Z w u) := by
    dsimp only [Uplus]
    rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
  change (∑ v∈V, f (outerDiffJoint X Y Z (u+v) u)) = ∑ w∈T, f (outerDiffJoint X Y Z w u)
  rw [htrans]
  apply sum_same_if_zero_outside Uplus T
  · intro w _ hw
    rw [outerDiffJoint_zero_outside_first X Y Z w u hw,hf]
  · intro w _ hw
    have hn : w-u∉V := fun hh =>
      hw (Finset.mem_image.mpr ⟨w-u,hh,by omega⟩)
    rw [outerDiffJoint_zero_outside_second_difference X Y Z w u hn,hf]

theorem outerDiffJoint_marginal_U (X Y Z : IntegerLaw) (u : ℤ) :
    (∑ v∈(Y.convolve Z.reflect).support, outerDiffJoint X Y Z (u+v) u) =
      (X.convolve Y.reflect).mass u := by
  have h := outerDiffJoint_recode X Y Z u id rfl
  exact (by simpa only [id_eq] using h : _ = _).trans (outerDiffJoint_sum_w X Y Z u)

theorem outerDiffJoint_marginal_V (X Y Z : IntegerLaw) (v : ℤ) :
    (∑ u∈(X.convolve Y.reflect).support, outerDiffJoint X Y Z (u+v) u) =
      (Y.convolve Z.reflect).mass v := by
  classical
  let U := (X.convolve Y.reflect).support
  have hs (a : ℤ) (ha : a∈X.support) :
      (∑ u∈U, Z.atPoint (a-(u+v))*Y.atPoint (a-u))=(Y.convolve Z.reflect).mass v := by
    let G := Y.support.image (fun y => a-y)
    have hG : G⊆U := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact sub_in_support X Y ha hy
    calc
      _ = ∑ u∈G, Z.atPoint (a-(u+v))*Y.atPoint (a-u) := by
        symm
        apply Finset.sum_subset hG
        intro u _ hu
        have hn : a-u∉Y.support := fun h =>
          hu (Finset.mem_image.mpr ⟨a-u,h,by omega⟩)
        simp [atPoint,hn]
      _ = ∑ y∈Y.support, Y.mass y*Z.atPoint (y-v) := by
        dsimp only [G]
        rw [Finset.sum_image (fun a' _ b' _ h => by omega)]
        apply Finset.sum_congr rfl
        intro y hy
        rw [show a-(a-y+v)=y-v by omega,show a-(a-y)=y by omega]
        simp [atPoint,hy,mul_comm]
      _ = _ := (difference_mass_left Y Z v).symm
  change (∑ u∈U, outerDiffJoint X Y Z (u+v) u)=_
  unfold outerDiffJoint
  rw [Finset.sum_comm]
  calc
    _ = ∑ a∈X.support, X.mass a*(∑ u∈U, Z.atPoint (a-(u+v))*Y.atPoint (a-u)) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun a ha => by rw [hs a ha]),← Finset.sum_mul,X.total,one_mul]

end IntegerLaw
end GoldbachWork

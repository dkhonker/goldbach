import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawAssociative
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDistance
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropySumChain
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

/-- Actual mass, zero-extended outside the declared finite support. -/
noncomputable def atPoint (X : IntegerLaw) (x : ℤ) : ℝ :=
  if x∈X.support then X.mass x else 0

theorem atPoint_nonneg (X : IntegerLaw) (x : ℤ) : 0≤X.atPoint x := by
  unfold atPoint
  split_ifs with h
  · exact X.nonneg x h
  · exact le_refl _

theorem convolve_mass_left (X Y : IntegerLaw) (z : ℤ) :
    (X.convolve Y).mass z = ∑ x∈X.support, X.mass x * Y.atPoint (z-x) := by
  rw [convolve_mass_comm,convolve_mass_right]
  rfl

theorem convolve_mass_zero_off (X Y : IntegerLaw) (z : ℤ) (hz : z∉(X.convolve Y).support) :
    (X.convolve Y).mass z=0 := by
  rw [convolve_mass_left]
  apply Finset.sum_eq_zero
  intro x hx
  have hn : z-x∉Y.support := fun hy => hz
    (Finset.mem_image.mpr ⟨(x,z-x),Finset.mem_product.mpr ⟨hx,hy⟩,by change x+(z-x)=z; omega⟩)
  simp [atPoint,hn]

theorem convolve_atPoint_eq_mass (X Y : IntegerLaw) (z : ℤ) :
    (X.convolve Y).atPoint z=(X.convolve Y).mass z := by
  unfold atPoint
  split_ifs with h
  · rfl
  · exact (convolve_mass_zero_off X Y z h).symm

/-- Conditioning kernel for X given the sum of X and an independent Y. -/
noncomputable def condFirst (X Y : IntegerLaw) (s x : ℤ) : ℝ :=
  X.mass x * Y.atPoint (s-x) / (X.convolve Y).mass s

noncomputable def conditionalSumEntropy (X Y : IntegerLaw) : ℝ :=
  ∑ s∈(X.convolve Y).support, (X.convolve Y).mass s*
    finiteEntropy X.support (condFirst X Y s)

theorem conv_atom_mass_le (X Y : IntegerLaw) {s x : ℤ} (hx : x∈X.support) :
    X.mass x*Y.atPoint (s-x) ≤ (X.convolve Y).mass s := by
  rw [convolve_mass_left]
  exact Finset.single_le_sum (fun i hi => mul_nonneg (X.nonneg i hi) (Y.atPoint_nonneg _)) hx

theorem condFirst_num_factor (X Y : IntegerLaw) {s x : ℤ} (hx : x∈X.support) :
    (X.convolve Y).mass s*condFirst X Y s x = X.mass x*Y.atPoint (s-x) := by
  unfold condFirst
  by_cases h : (X.convolve Y).mass s=0
  · have hval := conv_atom_mass_le X Y hx (s := s)
    rw [h] at hval
    have h0 := le_antisymm hval (mul_nonneg (X.nonneg x hx) (Y.atPoint_nonneg _))
    rw [h,h0,zero_mul]
  · field_simp

theorem condFirst_nonneg (X Y : IntegerLaw) {s x : ℤ}
    (hs : s∈(X.convolve Y).support) (hx : x∈X.support) :
    0≤condFirst X Y s x :=
  div_nonneg (mul_nonneg (X.nonneg x hx) (atPoint_nonneg Y _)) ((X.convolve Y).nonneg s hs)

theorem condFirst_entropy_chain (X Y : IntegerLaw) :
    X.entropy+Y.entropy=(X.convolve Y).entropy+X.conditionalSumEntropy Y := by
  have hsu (x : ℤ) (hx : x∈X.support) (y : ℤ) (hy : y∈Y.support) :
      x+y∈(X.convolve Y).support := by
    rw [convolve_support]
    exact Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩
  have h := independent_sum_entropy_chain X.support Y.support (X.convolve Y).support
    X.mass Y.mass hsu X.nonneg Y.nonneg X.total Y.total
  let p (z x : ℤ) := if z-x∈Y.support then X.mass x*Y.mass (z-x) else 0
  change X.entropy+Y.entropy = finiteEntropy (X.convolve Y).support (jointMarginal X.support p) +
    ∑ z∈(X.convolve Y).support, jointMarginal X.support p z*
      finiteEntropy X.support (jointConditional X.support p z) at h
  have hp (z x : ℤ) : p z x=X.mass x*Y.atPoint (z-x) := by
    unfold p atPoint
    split_ifs <;> simp_all
  have hM : jointMarginal X.support p=(X.convolve Y).mass := by
    funext z
    rw [jointMarginal, convolve_mass_left]
    apply Finset.sum_congr rfl
    intro x _
    exact hp z x
  have hC (z : ℤ) : jointConditional X.support p z=condFirst X Y z := by
    funext x
    unfold jointConditional condFirst
    rw [hM,hp]
  simpa only [hM,hC,conditionalSumEntropy,entropy,finiteEntropy] using h

end IntegerLaw
end GoldbachWork

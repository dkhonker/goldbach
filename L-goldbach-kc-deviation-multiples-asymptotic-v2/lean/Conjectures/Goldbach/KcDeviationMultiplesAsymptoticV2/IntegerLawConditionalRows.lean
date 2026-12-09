import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawConditionalSum
import Mathlib.Algebra.BigOperators.Field
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

/-- Shift-reindex an arbitrary weighted sum over a finite carrier
containing the translated support. The law is extended by zero. -/
theorem sum_shifted_atPoint (Y : IntegerLaw) (T : Finset ℤ) (a : ℤ) (f : ℤ→ℝ)
    (hT : Y.support.image (fun y => a+y)⊆T) :
    (∑ s∈T, Y.atPoint (s-a)*f s) = ∑ y∈Y.support, Y.mass y*f (a+y) := by
  classical
  calc
    _ = ∑ s∈Y.support.image (fun y => a+y), Y.atPoint (s-a)*f s := by
      symm
      apply Finset.sum_subset hT
      intro s _ hs
      have hn : s-a∉Y.support := fun h =>
        hs (Finset.mem_image.mpr ⟨s-a,h,by omega⟩)
      simp [atPoint,hn]
    _ = _ := by
      rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
      apply Finset.sum_congr rfl
      intro y hy
      rw [show a+y-a=y by omega]
      simp [atPoint,hy]

theorem shift_support_in_convolve (X Y : IntegerLaw) {a : ℤ} (ha : a∈X.support) :
    Y.support.image (fun y => a+y)⊆(X.convolve Y).support := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rw [convolve_support]
  exact Finset.mem_add.mpr ⟨a,ha,y,hy,rfl⟩

/-- A conditional probability law on the same exact carrier, with a
harmless fallback at a zero-probability conditioning value. -/
noncomputable def conditionalLaw (X Y : IntegerLaw) (s : ℤ) : IntegerLaw where
  support := X.support
  mass := if (X.convolve Y).mass s=0 then X.mass else condFirst X Y s
  nonneg := by
    intro x hx
    split_ifs with h
    · exact X.nonneg _ hx
    · have h0 : 0≤(X.convolve Y).mass s := by
        rw [← convolve_atPoint_eq_mass]
        exact atPoint_nonneg _ _
      exact div_nonneg (mul_nonneg (X.nonneg _ hx) (atPoint_nonneg _ _)) h0
  total := by
    split_ifs with h
    · exact X.total
    · simp only [condFirst,← Finset.sum_div,← convolve_mass_left]
      exact div_self h

theorem conditionalLaw_mass_times (X Y : IntegerLaw) (s : ℤ) {x : ℤ} (hx : x∈X.support) :
    (X.convolve Y).mass s*(conditionalLaw X Y s).mass x = X.mass x*Y.atPoint (s-x) := by
  change (X.convolve Y).mass s *
    ((if (X.convolve Y).mass s=0 then X.mass else condFirst X Y s) x) = _
  have h := condFirst_num_factor X Y hx (s := s)
  by_cases h0 : (X.convolve Y).mass s=0
  · simp only [h0,if_pos,zero_mul] at h ⊢
    exact h
  · simpa only [if_neg h0] using h

theorem conditionalLaw_mix_recovers (X Y : IntegerLaw) {x : ℤ} (hx : x∈X.support) :
    (∑ s∈(X.convolve Y).support, (X.convolve Y).mass s*(conditionalLaw X Y s).mass x)=X.mass x := by
  rw [Finset.sum_congr rfl (fun s _ => conditionalLaw_mass_times X Y s hx),←Finset.mul_sum]
  have h := sum_shifted_atPoint Y (X.convolve Y).support x (fun _=>1) (shift_support_in_convolve X Y hx)
  simp only [mul_one,Y.total] at h
  rw [h,mul_one]

theorem conditionalLaw_entropy_weight (X Y : IntegerLaw) (s : ℤ) :
    (X.convolve Y).mass s*(conditionalLaw X Y s).entropy =
      (X.convolve Y).mass s*finiteEntropy X.support (condFirst X Y s) := by
  by_cases h : (X.convolve Y).mass s=0
  · simp only [h,zero_mul]
  · simp only [conditionalLaw,entropy,finiteEntropy,if_neg h]

theorem conditionalLaw_entropy_mean (X Y : IntegerLaw) :
    (∑ s∈(X.convolve Y).support, (X.convolve Y).mass s*(conditionalLaw X Y s).entropy) =
      conditionalSumEntropy X Y :=
  Finset.sum_congr rfl (fun s _ => conditionalLaw_entropy_weight X Y s)

end IntegerLaw
end GoldbachWork

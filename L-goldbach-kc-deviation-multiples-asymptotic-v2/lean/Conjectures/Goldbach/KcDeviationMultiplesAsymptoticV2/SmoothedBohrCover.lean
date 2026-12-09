import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.DenseShiftBohr
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrConvexCover
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
open scoped BigOperators Pointwise

/-- Conditional covering theorem combining the exact spectral mass bound,
the half-mass subset, the radix rank reduction and Ruzsa covering. The
remaining analytic hypotheses are just the two entropy controls on a
smoothed law. The comparison U can be minus the original set A. -/
theorem smoothed_entropy_convex_cover
    (A Y : IntegerLaw) (U : Finset ℤ) (hU : U.Nonempty) (hUcard : U.card=A.support.card)
    (K eps d D : ℝ) (r k m : ℕ)
    (hK : 0≤K) (hAA : ((A.support+A.support).card:ℝ)≤K*(A.support.card:ℝ))
    (hA : ∀ x∈A.support, 0≤A.mass x)
    (he0 : 0≤eps) (he1 : eps^2<1) (hen : eps≤1/8)
    (hgain : (Y.convolve A).entropy-Y.entropy≤1/32)
    (hlower : Real.log (A.support.card:ℝ)-2*d≤A.entropy)
    (hH : ((Y.power m).convolve (IntegerLaw.uniform U hU)).entropy ≤ Real.log (U.card:ℝ)+D)
    (hdamp : D+Real.log 2≤2*(m:ℝ)*eps^2)
    (hwidth : (((2:ℕ)^k):ℝ)*((r:ℝ)+1)*eps≤1/8)
    (hpack : 16*Real.exp (D+4*d) < (((2:ℕ)^k)^r:ℝ)) :
    ∃ (Q F : Finset ℤ), (Q.card:ℝ)≤4*(A.support.card:ℝ)*Real.exp D ∧
      A.support⊆F+Q ∧ (F.card:ℝ)≤4*K*Real.exp (4*d) ∧
      ∃ s<r, ∃ C : Set (Fin s→ℝ), ∃ φ : (Fin s→ℤ) →+ ℤ,
        C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ (∀ x∈C, -x∈C) ∧
        (∀ q∈Q, ∃ x : Fin s→ℤ, (fun i => (x i:ℝ))∈C ∧ φ x=q) ∧
        (∀ x : Fin s→ℤ, (fun i => (x i:ℝ))∈C → φ x∈Q) := by
  let Γ : Set (AddCircle (1:ℝ)) := {t | 1-eps^2≤‖Y.fourier t‖}
  obtain ⟨nu,hnu,W,hW,hWcard⟩ := IntegerLaw.wide_bohr_size_of_convolution U hU Y m eps D hH hdamp
  rw [hUcard] at hWcard
  have hSpec (γ : Γ) : 1-eps^2≤‖∑ i∈Y.support, (Y.mass i:ℂ)*unitMode (nu γ) i‖ := by
    have hγ : 1-eps^2≤‖Y.fourier γ.val‖ := γ.property
    change 1-eps^2≤‖torusMass Y.support Y.mass γ.val‖ at hγ
    rw [← hnu γ,torusMass_apply] at hγ
    simpa only [fourier_real_phase,unitMode] using hγ
  obtain ⟨S,hS,hsCard,hsBohr⟩ := dense_subset_in_narrow_spectrum A Y nu eps d he0 he1 hA hgain hlower hSpec
  let a : ℝ := (A.support.card:ℝ)
  let s : ℝ := (S.card:ℝ)
  have ha : 0<a := by dsimp [a]; rw [← hUcard]; exact Nat.cast_pos.mpr hU.card_pos
  have hbase : 0<a*Real.exp (-4*d)/4 := by positivity
  have hsPos : 0<s := hbase.trans_le hsCard
  have hsne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hsPos)
  have hWsmall : (W.card:ℝ)<(S.card:ℝ)*(((2:ℕ)^k)^r:ℝ) := by
    calc
      _ ≤ 4*a*Real.exp D := hWcard
      _ = (a*Real.exp (-4*d)/4)*(16*Real.exp (D+4*d)) := by
        rw [Real.exp_add, show (-4:ℝ)*d=-(4*d) by ring, Real.exp_neg]
        field_simp [ (Real.exp_pos (4*d)).ne']
        <;> ring
      _ < (a*Real.exp (-4*d)/4)*(((2:ℕ)^k)^r:ℝ) := mul_lt_mul_of_pos_left hpack hbase
      _ ≤ _ := mul_le_mul_of_nonneg_right hsCard (by positivity)
  have hWsmall' : W.card<S.card*((2:ℕ)^k)^r := by exact_mod_cast hWsmall
  obtain ⟨Q,F,hQ,hcov,hF,hresult⟩ := finite_bohr_convex_cover nu A.support S W K hsne hS hAA
    eps (1/8) r k hen (by norm_num) hwidth hsBohr
    (fun x hx => by rw [← hW] at hx; exact hx) hWsmall'
  refine ⟨Q,F,?_ ,hcov,?_,hresult⟩
  · exact (by exact_mod_cast hQ : (Q.card:ℝ)≤(W.card:ℝ)).trans hWcard
  · calc
      _ ≤ K*a/s := hF
      _ ≤ K*a/(a*Real.exp (-4*d)/4) := div_le_div_of_nonneg_left (mul_nonneg hK ha.le) hbase hsCard
      _ = _ := by rw [show (-4:ℝ)*d=-(4*d) by ring, Real.exp_neg]; field_simp [ha.ne',(Real.exp_pos (4*d)).ne'] <;> ring

end GoldbachWork

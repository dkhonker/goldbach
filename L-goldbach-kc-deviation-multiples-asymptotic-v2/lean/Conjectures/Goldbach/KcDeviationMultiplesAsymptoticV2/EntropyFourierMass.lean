import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TorusWideBohr
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyCollision
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SpectrumOutside
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
open scoped BigOperators
open MeasureTheory AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Fourier polynomial of a real mass table, as a continuous function
on the normalized torus. -/
noncomputable def torusMass (s : Finset ℤ) (p : ℤ→ℝ) : C(AddCircle (1:ℝ),ℂ) :=
  ∑ i∈s, (p i:ℂ) • fourier i

theorem torusMass_apply (s : Finset ℤ) (p : ℤ→ℝ) (x : AddCircle (1:ℝ)) :
    torusMass s p x = ∑ i∈s, (p i:ℂ)*fourier i x := by
  simp only [torusMass,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

theorem torusMass_norm_le_one (s : Finset ℤ) (p : ℤ→ℝ)
    (hp : ∀ i∈s, 0≤p i) (hpp : ∑ i∈s, p i=1) (x : AddCircle (1:ℝ)) :
    ‖torusMass s p x‖≤1 := by
  rw [torusMass_apply]
  calc
    _ ≤ ∑ i∈s, ‖(p i:ℂ)*fourier i x‖ := norm_sum_le _ _
    _ = ∑ i∈s, p i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (hp i hi)]
    _ = _ := hpp

theorem torusMass_parseval (s : Finset ℤ) (p : ℤ→ℝ)
    (hp : ∀ i∈s, 0≤p i) :
    (∫ x, ‖torusMass s p x‖^2 ∂haarAddCircle) = ∑ i∈s, (p i)^2 := by
  simp only [torusMass_apply,finite_torus_parseval]
  exact Finset.sum_congr rfl fun i hi => by rw [Complex.norm_real,Real.norm_of_nonneg (hp i hi)]

/-- Exact Parseval lower mass from a finite entropy bound, used for the
smoothed convolutions. -/
theorem entropy_lower_bounds_torus_mass (s : Finset ℤ) (p : ℤ→ℝ) (H : ℝ)
    (hp : ∀ i∈s, 0≤p i) (hp1 : ∑ i∈s, p i=1)
    (hH : (∑ i∈s, Real.negMulLog (p i))≤H) :
    Real.exp (-H) ≤ ∫ x, ‖torusMass s p x‖^2 ∂haarAddCircle := by
  rw [torusMass_parseval s p hp]
  exact (Real.exp_le_exp.mpr (neg_le_neg hH)).trans (entropy_collision_lower s p hp hp1)

/-- Quantitative upper bound for a wide Bohr box obtained from a smoothed
law and the uniform law on a finite set. The conditional factorization
supplies the Fourier polynomial of their repeated convolution. -/
theorem wide_bohr_size_from_smoothed_entropy
    (A Y X : Finset ℤ) (hA : A.Nonempty) (p q : ℤ→ℝ) (m : ℕ) (eps D : ℝ)
    (hp : ∀ i∈Y, 0≤p i) (hp1 : ∑ i∈Y, p i=1)
    (hq : ∀ i∈X, 0≤q i) (hq1 : ∑ i∈X, q i=1)
    (hqH : (∑ i∈X, Real.negMulLog (q i)) ≤ Real.log (A.card:ℝ)+D)
    (hdamp : D+Real.log 2 ≤ 2*(m:ℝ)*eps^2)
    (hfactor : ∀ t, torusMass X q t = (torusMass Y p t)^m *
      torusMass A (fun _ => 1/(A.card:ℝ)) t) :
    let Γ : Set (AddCircle (1:ℝ)) := {t | 1-eps^2 ≤ ‖torusMass Y p t‖}
    ∃ nu : Γ→ℝ, (∀ t : Γ, (nu t : AddCircle (1:ℝ))=t.val) ∧
      ∃ W : Finset ℤ, (↑W : Set ℤ)=realBohr nu (1/8) ∧
        (W.card:ℝ) ≤ 4*(A.card:ℝ)*Real.exp D := by
  intro Γ
  have hA0 : 0<(A.card:ℝ) := Nat.cast_pos.mpr hA.card_pos
  let a : ℝ := (A.card:ℝ)
  let u : ℤ→ℝ := fun _ => 1/a
  have hu : ∀ i∈A, 0≤u i := fun _ _ => by dsimp [u]; positivity
  have hu1 : ∑ i∈A, u i=1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel hA0.ne'
  have hΓ : MeasurableSet Γ := measurableSet_le measurable_const (torusMass Y p).continuous.norm.measurable
  have hs (t : Γ) : ∃ z : ℝ, (z : AddCircle (1:ℝ))=t.val :=
    QuotientAddGroup.mk_surjective t.val
  choose nu hrep using hs
  let f t := ‖torusMass X q t‖^2
  let g t := ‖torusMass A u t‖^2
  have hf : Integrable f haarAddCircle :=
    ((torusMass X q).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g haarAddCircle :=
    ((torusMass A u).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := Real.exp (-D)/a
  have hL : 0<L := by dsimp [L]; positivity
  have htotal : L ≤ ∫ t, f t ∂haarAddCircle := by
    have hh := entropy_lower_bounds_torus_mass X q (Real.log a+D) hq hq1 hqH
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log a),Real.exp_log hA0] at hh
    simpa only [L,div_eq_mul_inv,mul_comm] using hh
  have hd (t : AddCircle (1:ℝ)) : f t = ‖torusMass Y p t‖^(2*m)*g t := by
    change ‖torusMass X q t‖^2 = _
    rw [hfactor,norm_mul,norm_pow,mul_pow,← pow_mul,mul_comm m 2]
  have hcap (t : AddCircle (1:ℝ)) (_ : t∈Γ) : f t≤1 := by
    rw [hd]
    exact mul_le_one₀
      (pow_le_one₀ (norm_nonneg _) (torusMass_norm_le_one Y p hp hp1 t))
      (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (torusMass_norm_le_one A u hu hu1 t))
  have hgint : (∫ t, g t ∂haarAddCircle)=1/a := by
    change (∫ t, ‖torusMass A u t‖^2 ∂haarAddCircle)=1/a
    rw [torusMass_parseval A u hu]
    change (∑ i∈A, (1/a)^2)=1/a
    rw [Finset.sum_const,nsmul_eq_mul]
    change a*(1/a)^2=1/a
    field_simp
  have hout : (∫ t in Γᶜ, f t ∂haarAddCircle) ≤ L/2 := by
    let E := Real.exp (-(2*(m:ℝ))*eps^2)
    have hRaw := outside_spectrum_integral haarAddCircle Γ hΓ f g hf hg E (Real.exp_pos _).le
      (fun _ => sq_nonneg _) (fun t ht => by
        rw [hd]
        exact mul_le_mul_of_nonneg_right
          (small_spectrum_power _ _ _ (norm_nonneg _)
            (le_of_lt (lt_of_not_ge ht))) (sq_nonneg _))
    have hE : E ≤ Real.exp (-D)/2 := by
      have h := Real.exp_le_exp.mpr (show -(2*(m:ℝ))*eps^2≤-D-Real.log 2 by linarith only [hdamp])
      simpa only [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)] using h
    rw [hgint] at hRaw
    exact hRaw.trans ((mul_le_mul_of_nonneg_right hE (by positivity : 0≤1/a)).trans_eq (by dsimp [L]; ring))
  obtain ⟨W,hW,hcard⟩ := wide_bohr_from_spectrum_mass Γ hΓ nu hrep f hf L hL htotal hout hcap
  refine ⟨nu,hrep,W,hW,hcard.trans_eq ?_⟩
  change 4/(Real.exp (-D)/a)=4*a*Real.exp D
  rw [Real.exp_neg]
  field_simp [hA0.ne',(Real.exp_pos D).ne'] <;> ring

end GoldbachWork

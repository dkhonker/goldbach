import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteParseval
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SpectrumMass
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseCongruence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrFourierLower
import Mathlib.Algebra.Order.Floor.Ring
namespace GoldbachWork
open scoped BigOperators
open MeasureTheory AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem fourier_real_phase (t : ℝ) (i : ℤ) :
    fourier i (t : AddCircle (1:ℝ)) =
    circleMap 0 1 (2*Real.pi*(t*(i:ℝ))) := by
  rw [fourier_coe_apply,circleMap_zero]
  simp only [div_one, Complex.ofReal_one,one_mul,Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_ofNat]
  congr 1
  ring

/-- The wide Bohr set is finite with the precise bound from the
whole-spectrum mass, not from sampling characters. The argument inserts
uniform Fourier mass on an arbitrary finite subset and uses Parseval. -/
theorem wide_bohr_from_spectrum_mass
    (Γ : Set (AddCircle (1:ℝ))) (hΓ : MeasurableSet Γ)
    (nu : Γ → ℝ) (hrep : ∀ t : Γ, (nu t : AddCircle (1:ℝ))=t.val)
    (f : AddCircle (1:ℝ) → ℝ) (hf : Integrable f haarAddCircle)
    (L : ℝ) (hL : 0<L)
    (htotal : L ≤ ∫ x, f x ∂haarAddCircle)
    (hout : (∫ x in Γᶜ, f x ∂haarAddCircle) ≤ L/2)
    (hcap : ∀ x∈Γ, f x≤1) :
    ∃ W : Finset ℤ, (↑W : Set ℤ)=realBohr nu (1/8) ∧ (W.card:ℝ)≤4/L := by
  classical
  let B := realBohr nu (1/8)
  have htest (F : Finset ℤ) (hF : (↑F : Set ℤ)⊆B) : (F.card:ℝ)≤4/L := by
    by_cases hne : F.Nonempty
    · let n := (F.card:ℝ)
      have hn : 0<n := by dsimp [n]; exact_mod_cast hne.card_pos
      let p : ℝ := 1/n
      have hp : 0≤p := by positivity
      have hps : ∑ _i∈F, p=1 := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_one_div_cancel hn.ne'
      let P : C(AddCircle (1:ℝ),ℂ) := ∑ i∈F, (p:ℂ) • fourier i
      have hP (x : AddCircle (1:ℝ)) : P x = ∑ i∈F, (p:ℂ)*fourier i x := by
        simp only [P,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      let g := fun x => ‖P x‖^2
      have hg : Integrable g haarAddCircle :=
        (P.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hparseval : (∫ x, g x ∂haarAddCircle)=1/n := by
        simp only [g,hP,finite_torus_parseval,Complex.norm_real,Real.norm_of_nonneg hp,
          Finset.sum_const,nsmul_eq_mul]
        change n*(1/n)^2=1/n
        field_simp
      have hwide (x : AddCircle (1:ℝ)) (hx : x∈Γ) : (1:ℝ)/2≤g x := by
        let t : Γ := ⟨x,hx⟩
        have hν := hrep t
        change (nu t : AddCircle (1:ℝ)) = x at hν
        have hphase (i : ℤ) (hi : i∈F) :
            ∃ k : ℤ, |nu t*(i:ℝ)+k|≤1/8 := hF hi t
        have h := wide_phase_fourier_sq_ge_half F (fun _ => p) (fun i => nu t*(i:ℝ))
          (fun _ _ => hp) hps hphase
        simpa only [g,hP,← hν,fourier_real_phase] using h
      exact spectrum_mass_bounds_cardinality haarAddCircle Γ hΓ f g hf hg L n hL hn
        htotal hout hcap hwide (fun _ => sq_nonneg _) hparseval
    · have h0 : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [h0,Finset.card_empty,Nat.cast_zero]
      positivity
  have hfin : B.Finite := by
    by_contra hInf
    obtain ⟨F,hF,hcard⟩ := (show B.Infinite from hInf).exists_subset_card_eq (⌈4/L⌉₊+1)
    have hh := htest F hF
    rw [hcard,Nat.cast_add,Nat.cast_one] at hh
    have hc := Nat.le_ceil (4/L)
    linarith only [hh,hc]
  refine ⟨hfin.toFinset,hfin.coe_toFinset,?_⟩
  exact htest hfin.toFinset hfin.coe_toFinset.subset

end GoldbachWork

module

public import SideTail.MajorComparison
public import Unit426ArcMeasure
public import Unit426MajorEnergy


@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.MajorComparison. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open MeasureTheory Real TernaryGoldbach

noncomputable section

namespace GoldbachEnergy

theorem major_from_pointwise_unit3_426 {N : ℕ} (hn : (3169173924735215236) ≤ N) (P : ℝ → ℂ)
    (hp : ∀ x ∈ Set.Ioc (0:ℝ) 1 \ minorArcs N,
      ‖wave N x - P x‖ ≤ 0.0026*N/Real.log N)
    (hi : IntegrableOn (fun x => (P x)^3*e (-(N*x))) (Set.Ioc (0:ℝ) 1 \ minorArcs N) volume)
    (hid : (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, (P x)^3*e (-(N*x))) = restrictedModel N) :
    (restrictedModel N).re - 0.0083*(N:ℝ)^2 ≤
      (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N x).re := by
  let S := Set.Ioc (0:ℝ) 1 \ minorArcs N
  have hn' : ((3169173924735215236:ℝ)) ≤ N := by exact_mod_cast hn
  have hc : Continuous (integrand N) := ((continuous_wave N (lt_of_lt_of_le (by norm_num) hn')).pow 3).mul
    (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hif : IntegrableOn (integrand N) S volume := hc.integrableOn_Ioc.mono_set Set.sdiff_subset
  have h := major_error_of_energy_unit3_426 hn' (measurableSet_Ioc.diff (measurable_minorArcs N))
    Set.sdiff_subset (major_length_unit3_426 hn') hp
  simp only [sub_mul,neg_mul] at h
  change ‖∫ x in S, integrand N x - (P x)^3*e (-(N*x))‖ ≤ _ at h
  rw [integral_sub hif hi,hid] at h
  have hv := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at hv; linarith only [hv]

end GoldbachEnergy

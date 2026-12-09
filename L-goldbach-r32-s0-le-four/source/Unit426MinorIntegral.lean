module

public import SideTail.MinorIntegral
public import Unit426FourierEnergy


@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.MinorIntegral. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open MeasureTheory TernaryGoldbach Real Filter

namespace GoldbachEnergy

theorem minor_integral_scaled_from_two_e19_unit3_426 (rh : RiemannHypothesis) {N c : ℝ} (hc : 0 ≤ c) (hn : (3169173924735215236) ≤ N) (htop : N≤10^20) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hsup : ∀ α ∈ E, ‖wave N α‖ ≤ c*N/Real.log N) :
    ‖∫ α in E, (wave N α)^3 * e (-N*α)‖ ≤ (c*0.497)*N^2 := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL : 0<Real.log N := Real.log_pos (by linarith)
  let B := c*N/Real.log N
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hw := continuous_wave N hn0
  let v := fun x : ℝ => (wave N x)^3 * e (-N*x)
  have hv : Continuous v := by
    apply (hw.pow 3).mul; exact continuous_e.comp (continuous_const.mul continuous_id)
  have hi : IntegrableOn (fun x => ‖wave N x‖^2) (Set.Ioc (0:ℝ) 1) volume := (hw.norm.pow 2).integrableOn_Ioc
  have him : ∫ x in E, ‖wave N x‖^2 ≤ ∫ x in Set.Ioc (0:ℝ) 1, ‖wave N x‖^2 :=
    setIntegral_mono_set hi (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun _ hx => hsub hx))
  calc ‖∫ x in E, v x‖ ≤ ∫ x in E, ‖v x‖ := norm_integral_le_integral_norm _
       _ ≤ ∫ x in E, B*‖wave N x‖^2 := by
         apply setIntegral_mono_on (hv.norm.integrableOn_Ioc.mono_set hsub)
           ((continuous_const.mul (hw.norm.pow 2)).integrableOn_Ioc.mono_set hsub) hE
         intro x hx
         simp only [v, norm_mul, norm_pow, norm_e, mul_one]
         calc ‖wave N x‖^3 = ‖wave N x‖ * ‖wave N x‖^2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (hsup x hx) (sq_nonneg _)
       _ = B*(∫ x in E, ‖wave N x‖^2) := integral_const_mul _ _
       _ ≤ B*(0.497*N*Real.log N) := mul_le_mul_of_nonneg_left (him.trans (integral_energy_from_rh_426 rh N htop hn)) hb
       _ = _ := by dsimp [B]; field_simp <;> ring

end GoldbachEnergy

module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section
namespace R32S0Four
theorem paired_width_exp44 :
    126.2*Real.sqrt ((12851600143681414292:ℕ):ℝ)+2≤((452416001800:ℕ):ℝ) := by
  have h : Real.sqrt ((12851600143681414292:ℕ):ℝ)≤3584912851 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  push_cast at h ⊢
  linarith only [h]
theorem paired_width_exp437 :
    126.2*Real.sqrt ((9520743728502048921:ℕ):ℝ)+2≤((389398964796:ℕ):ℝ) := by
  have h : Real.sqrt ((9520743728502048921:ℕ):ℝ)≤3085570244 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  push_cast at h ⊢
  linarith only [h]
end R32S0Four

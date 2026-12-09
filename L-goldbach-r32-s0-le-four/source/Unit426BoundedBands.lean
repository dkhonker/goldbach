module

public import SideProfile.BoundedBands
public import Unit426ArcSeparation
public import Unit426BoundedMajor

public import Unit426Budget
public import Unit426Log
@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideProfile.BoundedBands. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real TernaryGoldbach

noncomputable section

namespace GoldbachEnergy

theorem log_floor_two_e19_unit3_426 {N : ℝ} (hn : 3169173924735215236 ≤ N) : 42.6 ≤ Real.log N := unit426_log hn

theorem minor_of_major_geometry_unit3_426 {N : ℝ} (hn : 3169173924735215236 ≤ N) (hl : Real.log N ≤ 56)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ modulusCutoff N)
    {δ : ℝ} (hd : |δ| ≤ 2*Real.log N/q.totient) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u + minorPrincipalBudget N q δ ≤ 0.69*N/Real.log N := by
  obtain ⟨g,u,h⟩ := major_budget_bounded_unit3_426 hn hl q hq hq' δ hd
  refine ⟨g,u,?_⟩
  have hL := log_two_e19_unit3_426 hn
  have h0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hp := min_le_left (minorConstant N*N/Real.log N) ((N/q.totient)/‖twistRate δ‖)
  have hc : minorConstant N ≤ 0.096 := by unfold minorConstant; split <;> norm_num
  change _ + min _ _ ≤ _
  apply (add_le_add h hp).trans
  rw [← add_div,le_div_iff₀ hL0]
  rw [div_mul_cancel₀ _ hL0.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hc h0.le,h0]

end GoldbachEnergy

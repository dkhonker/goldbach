module
public import LowStripFromBudget
public import LowStripBudget
public import HighStripAssemble
@[expose] public section
namespace R32S0Four
theorem analytic_tail_2e19_of_platform_inputs (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    TernaryGoldbach.TernaryGoldbachFrom (2*10^19) :=
  tail_2e19_from_checked_budget lower_strip_checked_budget (analytic_tail_1e20_of_platform_inputs rh grh) rh grh
end R32S0Four

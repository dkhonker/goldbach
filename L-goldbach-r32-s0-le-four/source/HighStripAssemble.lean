module
public import HighStripFromBudget
public import HighStripBudgetChecked
@[expose] public section
namespace R32S0Four
theorem analytic_tail_1e20_of_platform_inputs (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    TernaryGoldbach.TernaryGoldbachFrom (10^20) :=
  tail_1e20_from_checked_budget upper_strip_checked_budget rh grh
end R32S0Four

module
public import SideTail.TernaryGoldbach.Statement
import SurgicalFloorRouteGlue
import SurgicalFloorLowStripBudget
import LowStripAssemble
@[expose] public section
namespace R32S0Four
theorem odd_tail_floor44_explicit
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    TernaryGoldbach.TernaryGoldbachFrom 19954785287379164334 :=
  odd_tail_floor44_of_budget lower_strip_checked_budget_floor44 rh grh (analytic_tail_2e19_of_platform_inputs rh grh)
end R32S0Four

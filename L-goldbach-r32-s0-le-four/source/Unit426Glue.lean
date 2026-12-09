module
public import SideTail.TernaryGoldbach.Statement
import Unit426RouteGlue
import Unit426LowStripBudget
import SurgicalFloorGlue
@[expose] public section
namespace R32S0Four
theorem unit426_odd_explicit
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∀ n : ℕ, 3169173924735215236≤n → Odd n → ¬3∣n → TernaryGoldbach.IsSumOfThreePrimes n :=
  unit426_odd_of_low_budgets lower_strip_checked_budget_unit3_426 rh grh (odd_tail_floor44_explicit rh grh)
end R32S0Four

module
public import SideTail.LargeTail
public import HighStripNumbers
@[expose] public section
namespace R32S0Four
theorem tail_1e20_from_checked_budget
    (hbudget : ∀ N : ℝ, 10^20 ≤ N → Real.log N ≤ 56 →
      GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N)
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    TernaryGoldbach.TernaryGoldbachFrom (10^20) := by
  intro n ho hn
  by_cases hi : 56 ≤ Real.log n
  · exact GoldbachFinite.large_from_log56 rh grh ho (high_nat_pair hn) hi
  · obtain ⟨hm,hM⟩ := hbudget n (high_real_of_nat hn) (le_of_not_ge hi)
    exact GoldbachFinite.large_from_numeric rh grh ho (high_nat_pair hn) hm hM
end R32S0Four

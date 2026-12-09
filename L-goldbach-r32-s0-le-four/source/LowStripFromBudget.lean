module
public import SideTail.LargeTail
public import LowStripNumbers
@[expose] public section
namespace R32S0Four
theorem tail_2e19_from_checked_budget
    (hbudget : ∀ N : ℝ, 2*10^19 ≤ N → N < 10^20 → Real.log N ≤ 56 →
      GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N)
    (upper : TernaryGoldbach.TernaryGoldbachFrom (10^20))
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    TernaryGoldbach.TernaryGoldbachFrom (2*10^19) := by
  intro n ho hn
  by_cases hi : 10^20 ≤ n
  · exact upper n ho hi
  by_cases hL : 56 ≤ Real.log n
  · exact GoldbachFinite.large_from_log56 rh grh ho hn hL
  · obtain ⟨hm,hM⟩ := hbudget n (lower_real_of_nat hn) (below_high_real (lt_of_not_ge hi)) (le_of_not_ge hL)
    exact GoldbachFinite.large_from_numeric rh grh ho hn hm hM
end R32S0Four

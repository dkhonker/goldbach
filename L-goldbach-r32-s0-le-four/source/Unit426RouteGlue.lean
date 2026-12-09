module
public import Unit426NumericAssembly
public import SideProfile.BoundedBands
@[expose] public section
namespace R32S0Four
theorem unit426_odd_of_low_budgets
    (budget : ∀ N : ℝ, 3169173924735215236≤N → N<10^20 → Real.log N≤56 →
      GoldbachEnergy.Unit426MinorBudgetAt N ∧ GoldbachEnergy.Unit426MajorBudgetAt N)
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    (earlier : TernaryGoldbach.TernaryGoldbachFrom 19954785287379164334)
    (n : ℕ) (hn : 3169173924735215236≤n) (ho : Odd n) (hp : ¬3∣n) :
    TernaryGoldbach.IsSumOfThreePrimes n := by
  by_cases hl : 19954785287379164334≤n
  · exact earlier n ho hl
  have hC : (3169173924735215236:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n:ℝ)<10^20 := by exact_mod_cast (show n<10^20 by omega)
  have hN : 0<(n:ℝ) := lt_of_lt_of_le (by norm_num) hC
  have hlog := (Real.log_le_log hN hu.le).trans GoldbachEnergy.split_log_bounds.2
  obtain ⟨hm,hM⟩ := budget n hC hu (by linarith)
  exact GoldbachFinite.large_from_numeric_unit3_426 rh grh ho hp hn (by omega) hm hM
end R32S0Four

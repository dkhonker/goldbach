module

public import SideTail.NumericAssembly
public import Unit426LowerModel
public import Unit426MajorNumerics
public import Unit426MinorNumerics

public import Unit426Budget
@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.NumericAssembly. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real MeasureTheory TernaryGoldbach GoldbachEnergy GoldbachRoute

namespace GoldbachFinite

theorem large_from_numeric_unit3_426 (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℕ} (ho : Odd N) (hn3 : ¬3∣N) (hn : 3169173924735215236≤N)
    (htop : N≤10^20) (hmin : Unit426MinorBudgetAt N) (hmaj : Unit426MajorBudgetAt N) : IsSumOfThreePrimes N := by
  have hnr : (3169173924735215236:ℝ)≤N := by exact_mod_cast hn
  apply primes_from_two_e19_comparison_unit3_426 rh ho hn3 hn htop (minor_of_numeric_unit3_426 rh grh hnr hmin)
  have hh := major_of_numeric_unit3_426 rh grh hn hmaj
  linarith only [hh,sq_nonneg (N:ℝ)]

end GoldbachFinite

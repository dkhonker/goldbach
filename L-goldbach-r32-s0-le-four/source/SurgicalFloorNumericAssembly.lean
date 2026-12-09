module

public import SideTail.NumericAssembly
public import SurgicalFloorLowerModel
public import SurgicalFloorMajorNumerics
public import SurgicalFloorMinorNumerics

@[expose] public section

/-! Threshold-only adaptation from pinned ternary-goldbach source, as locally split in SideTail.NumericAssembly. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real MeasureTheory TernaryGoldbach GoldbachEnergy GoldbachRoute

namespace GoldbachFinite

theorem large_from_numeric_floor44 (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℕ} (ho : Odd N) (hn : 19954785287379164334≤N)
    (hmin : MinorBudgetAt N) (hmaj : MajorBudgetAt N) : IsSumOfThreePrimes N := by
  have hnr : (19954785287379164334:ℝ)≤N := by exact_mod_cast hn
  apply primes_from_two_e19_comparison_floor44 ho hn (minor_of_numeric_floor44 rh grh hnr hmin)
  have hh := major_of_numeric_floor44 rh grh hn hmaj
  linarith only [hh,sq_nonneg (N:ℝ)]

end GoldbachFinite

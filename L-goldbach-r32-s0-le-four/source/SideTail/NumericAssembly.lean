module

public import SideTail.LowerModel
public import SideTail.MajorNumerics
public import SideTail.MinorNumerics

@[expose] public section


open Real MeasureTheory TernaryGoldbach GoldbachEnergy GoldbachRoute
namespace GoldbachFinite

/-- Large case with entirely real numerical hypotheses for each odd height. -/
theorem large_from_numeric (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℕ} (ho : Odd N) (hn : 2*10^19≤N)
    (hmin : MinorBudgetAt N) (hmaj : MajorBudgetAt N) : IsSumOfThreePrimes N := by
  have hnr : (2:ℝ)*10^19≤N := by exact_mod_cast hn
  apply primes_from_two_e19_comparison ho hn (minor_of_numeric rh grh hnr hmin)
  have hh := major_of_numeric rh grh hn hmaj
  linarith only [hh,sq_nonneg (N:ℝ)]

#print axioms large_from_numeric
end GoldbachFinite

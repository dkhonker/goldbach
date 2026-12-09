module
public import SideTail.MinorNumerics
public import SideTail.MajorNumerics
@[expose] public section
namespace GoldbachEnergy
/-- Relaxed pointwise errors suffice for odd inputs coprime to 3. -/
def Unit426MinorBudgetAt (N : ℝ) : Prop :=
  ∀ q : ℕ, 0<q → (q:ℝ) ≤ minorOrder N → ∀ δ : ℝ, |δ| ≤ N/(minorOrder N*q) →
    ∃ g u : ZeroTiling, twistedBudget N q δ g u+minorPrincipalBudget N q δ ≤ 0.69*N/Real.log N
def Unit426MajorBudgetAt (N : ℝ) : Prop :=
  ∀ q : ℕ, 0<q → (q:ℝ) ≤ modulusCutoff N → ∀ δ : ℝ, |δ| ≤ 2*Real.log N/q.totient →
    ∃ g u : ZeroTiling, twistedBudget N q δ g u ≤ 0.0026*N/Real.log N
end GoldbachEnergy

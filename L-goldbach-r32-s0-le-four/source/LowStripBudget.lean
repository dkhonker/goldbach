module
public import LowStripRoute
public import SideLow.ProfileGroup0
public import SideLow.ProfileGroup1
@[expose] public section
namespace R32S0Four
theorem lower_strip_checked_budget : ∀ N : ℝ, 2*10^19 ≤ N → N < 10^20 → Real.log N ≤ 56 →
    GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N := by
  intro N hN htop hL
  exact ⟨GoldbachEnergy.Profile.bounded_minor_low ProfileGroup0.rows ProfileGroup1.rows hN htop hL,
    GoldbachEnergy.major_budget_bounded hN hL⟩
end R32S0Four

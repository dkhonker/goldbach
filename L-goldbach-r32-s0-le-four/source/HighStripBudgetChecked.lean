module
public import SideProfile.ProfileGroup2
public import SideProfile.ProfileGroup3
public import SideProfile.ProfileRoute

public import HighStripNumbers

@[expose] public section
namespace R32S0Four
theorem upper_strip_checked_budget : ∀ N : ℝ, 10^20 ≤ N → Real.log N ≤ 56 →
    GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N := by
  intro N hN hL
  refine ⟨GoldbachEnergy.Profile.bounded_minor_high ProfileGroup2.rows ProfileGroup3.rows hN hL,?_⟩
  exact GoldbachEnergy.major_budget_bounded (high_real_pair hN) hL
end R32S0Four

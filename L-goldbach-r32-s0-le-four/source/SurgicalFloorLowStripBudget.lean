module

public import LowStripBudget
public import SurgicalFloorBoundedMajor
public import SurgicalFloorLowStripRoute

@[expose] public section

/-! Threshold-only adaptation from pinned ternary-goldbach source, as locally split in LowStripBudget. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

namespace R32S0Four

theorem lower_strip_checked_budget_floor44 : ∀ N : ℝ, 19954785287379164334 ≤ N → N < 10^20 → Real.log N ≤ 56 →
    GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N := by
  intro N hN htop hL
  exact ⟨GoldbachEnergy.Profile.bounded_minor_low_floor44 ProfileGroup0.rows ProfileGroup1.rows hN htop hL,
    GoldbachEnergy.major_budget_bounded_floor44 hN hL⟩

end R32S0Four

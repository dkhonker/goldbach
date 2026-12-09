module

public import LowStripBudget
public import Repriced426Rows
public import Unit426BoundedMajor
public import Unit426LowStripRoute

public import Unit426Budget
@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in LowStripBudget. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

namespace R32S0Four

theorem lower_strip_checked_budget_unit3_426 : ∀ N : ℝ, 3169173924735215236 ≤ N → N < 10^20 → Real.log N ≤ 56 →
    GoldbachEnergy.Unit426MinorBudgetAt N ∧ GoldbachEnergy.Unit426MajorBudgetAt N := by
  intro N hN htop hL
  exact ⟨GoldbachEnergy.Profile.bounded_minor_low_unit3_426 GoldbachEnergy.Profile.all_reprice426_group0 GoldbachEnergy.Profile.all_reprice426_group1 hN htop hL,
    GoldbachEnergy.major_budget_bounded_unit3_426 hN hL⟩

end R32S0Four

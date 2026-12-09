module
public import SurgicalFloorNumericAssembly
public import SideProfile.BoundedBands
@[expose] public section
namespace R32S0Four
theorem odd_tail_floor44_of_budget
    (budget : ∀ N : ℝ, 19954785287379164334 ≤ N → N < 10^20 → Real.log N ≤ 56 →
      GoldbachEnergy.MinorBudgetAt N ∧ GoldbachEnergy.MajorBudgetAt N)
    (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (earlier : TernaryGoldbach.TernaryGoldbachFrom (2*10^19)) :
    TernaryGoldbach.TernaryGoldbachFrom 19954785287379164334 := by
  intro n ho hn
  by_cases hl : 2*10^19 ≤ n
  · exact earlier n ho hl
  have hC : (19954785287379164334:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n:ℝ)<10^20 := by exact_mod_cast (show n<10^20 by omega)
  have hN : 0<(n:ℝ) := lt_of_lt_of_le (by norm_num) hC
  have hlog := (Real.log_le_log hN hu.le).trans GoldbachEnergy.split_log_bounds.2
  obtain ⟨hm,hM⟩ := budget n hC hu (by linarith)
  exact GoldbachFinite.large_from_numeric_floor44 rh grh ho hn hm hM

end R32S0Four

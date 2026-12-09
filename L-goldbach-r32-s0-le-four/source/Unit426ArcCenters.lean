module

public import SideTail.ArcCenters
public import Unit426ArcSeparation


@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.ArcCenters. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real Set Finset

noncomputable section

namespace GoldbachEnergy

private theorem one_below_cutoff {N : ℝ} (hn : (3169173924735215236) ≤ N) : 1 ≤ modulusCutoff N := by
  have h := log_two_e19_unit3_426 hn
  unfold modulusCutoff; nlinarith [sq_nonneg (Real.log N-42.6)]

theorem centre_in_unit_unit3_426 {N α : ℝ} (hn : (3169173924735215236) ≤ N) {r : ℚ}
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (hx : α ∈ Set.Icc (0:ℝ) 1) (ha : α ∈ window N r) :
    0 ≤ r ∧ r ≤ 1 := by
  have hn1 : 1≤N := le_trans (by norm_num) hn
  have hR := radius_nonneg hn1 r.den
  have hR0 := radius_nonneg hn1 1
  constructor
  · by_contra! h
    have h' : (r:ℝ)<0 := by exact_mod_cast h
    exact Set.disjoint_left.mp (disjoint_central_windows_from_two_e19_unit3_426 hn h.ne hr (s:=0) (by simpa using one_below_cutoff hn))
      (show (0:ℝ) ∈ window N r from ⟨by linarith,le_trans hx.1 ha.2⟩) (by simpa using hR0)
  · by_contra! h
    have h' : 1<(r:ℝ) := by exact_mod_cast h
    exact Set.disjoint_left.mp (disjoint_central_windows_from_two_e19_unit3_426 hn h.ne' hr (s:=1) (by simpa using one_below_cutoff hn))
      (show (1:ℝ) ∈ window N r from ⟨ha.1.trans hx.2,by linarith⟩) (by simpa using hR0)

theorem interior_window_unit3_426 {N : ℝ} (hn : (3169173924735215236) ≤ N) {r : ℚ}
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (h0 : 0 < r) (h1 : r < 1) :
    window N r ⊆ Ioo 0 1 := by
  have hR := radius_nonneg (le_trans (by norm_num) hn : 1≤N)
  have hd0 := Set.disjoint_left.mp (disjoint_central_windows_from_two_e19_unit3_426 hn h0.ne' hr (s:=0) (by simpa using one_below_cutoff hn))
  have hd1 := Set.disjoint_left.mp (disjoint_central_windows_from_two_e19_unit3_426 hn h1.ne hr (s:=1) (by simpa using one_below_cutoff hn))
  have hr0 : 0<(r:ℝ) := by exact_mod_cast h0
  have hr1 : (r:ℝ)<1 := by exact_mod_cast h1
  intro x hx
  constructor
  · by_contra! h
    exact hd0 (show (0:ℝ) ∈ window N r from ⟨hx.1.trans h,by linarith [hR r.den]⟩)
      (by simp [radius_nonneg (le_trans (by norm_num) hn : 1≤N)])
  · by_contra! h
    exact hd1 (show (1:ℝ) ∈ window N r from ⟨by linarith [hR r.den],h.trans hx.2⟩)
      (by simp [radius_nonneg (le_trans (by norm_num) hn : 1≤N)])

end GoldbachEnergy

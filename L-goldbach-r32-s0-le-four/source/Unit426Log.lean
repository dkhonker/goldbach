module
public import SideTail.LogCertificate
@[expose] public section
/- Locally adapted from pinned ternary-goldbach source, Apache-2.0; namespaced independent cutoff. -/
namespace GoldbachEnergy
theorem unit426_log {N : ℝ} (hn : 3169173924735215236≤N) : 42.6≤Real.log N := by
  have h:=lower_log_certificate 42 (3/5) 3169173924735215236 (by norm_num) (by norm_num) (by norm_num [expPoly])
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<3169173924735215236) hn)
  norm_num at h ⊢
  linarith
end GoldbachEnergy

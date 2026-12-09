module

public import SideTail.LowerRatio


public import Unit426Log
public import Unit426Phi
@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.LowerRatio. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real

namespace GoldbachEnergy

namespace LowerDenominators

end LowerDenominators

theorem lower_principal_ratio_unit3_426 {N : ℝ} (hn : 3169173924735215236 ≤ N) (q : ℕ)
    (hq : 1.1*(Real.log N)^2 < q) : Real.log N/(q.totient:ℝ) < 0.096 := by
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hn
  have hL : 42.6≤Real.log N := unit426_log hn
  have hqi : 1997 ≤ q := by
    by_contra! hc
    have h' : (q:ℝ) ≤ 1996 := by exact_mod_cast (show q ≤ 1996 by omega)
    nlinarith [sq_nonneg (Real.log N-42.6)]
  have hφ : (99:ℝ)*q < (q.totient:ℝ)^2 := by
    by_cases hh : 2100 ≤ q
    · exact_mod_cast LowerDenominators.lower_phi_ratio q hh
    exact_mod_cast Unit426Phi.cover q hqi (by omega)
  have hf : (0:ℝ)<q.totient := by exact_mod_cast (Nat.totient_pos.mpr (show 0<q by omega))
  rw [div_lt_iff₀ hf]
  by_contra! hu
  have hs := sq_le_sq' (show -(Real.log N) ≤ 0.096*(q.totient:ℝ) by linarith) hu
  nlinarith

end GoldbachEnergy

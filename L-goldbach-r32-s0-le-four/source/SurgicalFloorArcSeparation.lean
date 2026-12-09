module

public import SideTail.ArcSeparation

@[expose] public section

/-! Threshold-only adaptation from pinned ternary-goldbach source, as locally split in SideTail.ArcSeparation. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real Set

noncomputable section

namespace GoldbachEnergy

theorem log_two_e19_floor44 {N : ℝ} (hn : 19954785287379164334 ≤ N) : 44 ≤ Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  apply (Real.le_log_iff_exp_le hn0).mpr
  calc Real.exp 44 = Real.exp 1^44 := by rw [← Real.exp_nat_mul]; norm_num
       _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
       _ ≤ 19954785287379164334 := by norm_num
       _ ≤ _ := hn

theorem separation_budget_from_two_e19_floor44 {N : ℝ} (hn : (19954785287379164334) ≤ N) :
    4*Real.log N*(modulusCutoff N)^2 < N := by
  have h0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hl := log_two_e19_floor44 hn
  have hL : 0<Real.log N := by linarith
  have h := Real.pow_div_factorial_le_exp (Real.log N) hL.le 9
  rw [Real.exp_log h0] at h
  have hf : ((9:ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤44) hl 4
  have ht : 4.84*362880 < (Real.log N)^4 := by linarith
  have h₅ : 0 < (Real.log N)^5 := by positivity
  unfold modulusCutoff
  nlinarith only [mul_lt_mul_of_pos_right ht h₅,h]

theorem disjoint_central_windows_from_two_e19_floor44 {N : ℝ} (hn : (19954785287379164334) ≤ N) {r s : ℚ} (hrs : r ≠ s)
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (hs : (s.den:ℝ) ≤ modulusCutoff N) :
    Disjoint (Icc ((r:ℝ)-radius N r.den) ((r:ℝ)+radius N r.den))
      (Icc ((s:ℝ)-radius N s.den) ((s:ℝ)+radius N s.den)) := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL := Real.log_pos (show 1<N from lt_of_lt_of_le (by norm_num) hn)
  have hden (a : ℚ) : 0<(a.den:ℝ) := by exact_mod_cast a.pos
  have hφ (a : ℚ) : (1:ℝ) ≤ a.den.totient := by exact_mod_cast Nat.totient_pos.mpr a.pos
  have hrad (a : ℚ) : radius N a.den ≤ 2*Real.log N/N := by
    apply div_le_div_of_nonneg_left (by positivity) hn0
    simpa using mul_le_mul_of_nonneg_right (hφ a) hn0.le
  have hsmall : 4*Real.log N/N < 1/((r.den:ℝ)*s.den) := by
    rw [div_lt_div_iff₀ hn0 (mul_pos (hden r) (hden s)),one_mul]
    have hprod := mul_le_mul hr hs (hden s).le ((hden r).le.trans hr)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_lt (by simpa [sq] using separation_budget_from_two_e19_floor44 hn)
  refine Set.disjoint_left.mpr fun t ht hu => ?_
  have hd := rat_distance_lower hrs
  have hd' : |(r:ℝ)-s| ≤ radius N r.den + radius N s.den := by
    apply abs_le.mpr
    exact ⟨by linarith [ht.1,hu.2,ht.2,hu.1],by linarith [ht.1,hu.2,ht.2,hu.1]⟩
  apply (not_lt_of_ge (hd.trans (hd'.trans ((add_le_add (hrad r) (hrad s)).trans_eq (by ring))))) hsmall

end GoldbachEnergy

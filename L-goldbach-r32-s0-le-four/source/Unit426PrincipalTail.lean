module

public import SideTail.PrincipalTail


@[expose] public section

/-! Unit-3 lower-strip adaptation from pinned ternary-goldbach source, as locally split in SideTail.PrincipalTail. All unchanged public definitions and numeric certificates are imported unmodified. Original authors and licensing are retained in the source archive. -/

open Real MeasureTheory Set Filter Finset ArithmeticFunction TernaryGoldbach

open scoped ArithmeticFunction.Moebius

noncomputable section

namespace GoldbachEnergy

theorem sum_principal_tails_from_two_e19_unit3_426 {N : ℝ} (hN : (3169173924735215236)≤N) :
    (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, (q.totient:ℝ) *
      ((∫ t in Ioi (radius N q), ‖principalWave N q t‖^3) +
       (∫ t in Ioi (radius N q), ‖principalWave N q (-t)‖^3))) ≤ 0.00112*N^2 := by
  have hn : 1<N := lt_of_lt_of_le (by norm_num) hN
  have hl := Real.log_pos hn
  have hQ : (⌊modulusCutoff N⌋₊:ℝ) ≤ 1.1*(Real.log N)^2 :=
    Nat.floor_le (by unfold modulusCutoff; positivity)
  calc _ ≤ ∑ _q ∈ Icc 1 ⌊modulusCutoff N⌋₊, N^2/(32*π^3*(Real.log N)^2) := by
         apply sum_le_sum
         intro q hq
         have hp : 0<q := (Finset.mem_Icc.mp hq).1
         have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
         apply (mul_le_mul_of_nonneg_left (principal_two_tails hn hp) hφ.le).trans_eq
         field_simp
       _ ≤ _ := by
         simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
         rw [mul_div_assoc', div_le_iff₀ (by positivity)]
         have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14) (by linarith [Real.pi_gt_d6] : 3.14 ≤ π) 3
         have hc : 1.1 ≤ 0.00112*32*π^3 := by linarith
         calc _ ≤ (1.1*(Real.log N)^2)*N^2 := mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
              _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg (Real.log N)) (sq_nonneg N))]

end GoldbachEnergy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace GoldbachWork

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- The logarithmic parameter and the cover exponent after the
polynomial inverse theorem blows up the doubling constant. -/
theorem weighted_cover_scale (K : ℝ) (hK : 1≤K) :
    let z := Real.log (2*K)
    let y := z*Real.log (2+z)
    let F := (2*K)^1320
    let w := Real.log (2*F)
    0<z ∧ z≤2*y ∧ 1≤F ∧ F=Real.exp (1320*z) ∧
      64*K≤F ∧ 0<w ∧ w≤1321*z ∧ w*Real.log (2+w)≤4000000*y := by
  intro z y F w
  have hk0 : 0<K := zero_lt_one.trans_le hK
  have hhalf : (1:ℝ)/2≤Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [one_div,Real.log_inv] at hh
    linarith only [hh]
  have hz2 : Real.log 2≤z := Real.log_le_log (by norm_num)
    (by linarith only [hK] : (2:ℝ)≤2*K)
  have hz0 : 0<z := by linarith only [hhalf,hz2]
  have hzlog : (1:ℝ)/2≤Real.log (2+z) := hhalf.trans
    (Real.log_le_log (by norm_num) (by linarith only [hz0] : (2:ℝ)≤2+z))
  have hzy : z≤2*y := by
    have hh := mul_le_mul_of_nonneg_left hzlog hz0.le
    dsimp only [y]
    nlinarith only [hh]
  have hF : 1≤F := one_le_pow₀ (by linarith only [hK])
  have hF0 : (0:ℝ)<F := lt_of_lt_of_le (a := (0:ℝ)) (b := (1:ℝ)) (c := F) zero_lt_one hF
  have hFexp : F=Real.exp (1320*z) := by
    have hh : Real.log F=1320*z := by dsimp only [F,z]; rw [Real.log_pow]; norm_num
    exact (Real.exp_log (x := F) hF0).symm.trans (congrArg Real.exp hh)
  have h64 : 64*K≤F := by
    have hk6 : K≤K^6 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hK (by decide : 1≤6) : K^1≤K^6)
    have hh : 64*K≤(2*K)^6 := by rw [mul_pow]; norm_num; linarith only [hk6]
    change 64*K≤(2*K)^1320
    exact hh.trans (pow_le_pow_right₀ (show (1:ℝ)≤2*K by linarith only [hK]) (by decide : (6:ℕ)≤1320))
  have hw2 : Real.log 2≤w := Real.log_le_log (by norm_num)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hF (show (0:ℝ)≤2 by norm_num))
  have hw0 : 0<w := by linarith only [hhalf,hw2]
  have hwz : w≤1321*z := by
    change Real.log (2*F)≤1321*z
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hF0.ne',hFexp,Real.log_exp]
    linarith only [hz2]
  have hh := Real.log_le_log (show 0<2+w by linarith only [hw0])
    (show 2+w≤1321*(2+z) by linarith only [hwz])
  rw [Real.log_mul (by norm_num) (by linarith only [hz0])] at hh
  have hbound : Real.log (1321:ℝ)≤1320 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1321)
    linarith only [hh]
  have hL : Real.log (2+w)≤2641*Real.log (2+z) := by
    linarith only [hh,hbound,hzlog]
  have hwL : 0≤Real.log (2+w) := Real.log_nonneg (by linarith only [hw0])
  refine ⟨hz0,hzy,hF,hFexp,h64,hw0,hwz,?_⟩
  calc
    _ ≤ (1321*z)*(2641*Real.log (2+z)) := mul_le_mul hwz hL hwL (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show (1321:ℝ)*2641≤4000000 by norm_num)
        (show 0≤y by dsimp only [y]; exact mul_nonneg hz0.le (by linarith only [hzlog]))
      dsimp only [y] at hh ⊢
      nlinarith only [hh]

end GoldbachWork

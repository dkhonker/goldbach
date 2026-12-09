import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.MultiplesBridge
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TupleMoments
import Mathlib.Tactic.Linarith
namespace GoldbachWork

/-- Endpoint moment versus the assumed large exceptional set.  Logarithms
make the exact budget in (89)–(90) additive. -/
theorem log_energy_budget (b m C theta L j P A R : ℝ)
    (hb : 0<b) (hm : 0<m) (hc : 0<C) (ht : 0<theta) (hL : 0<L) (hP : 0<P)
    (hLarge : Real.sqrt m*Real.exp (-A)≤b)
    (hMom : theta^(2*j)/(C^(2*j)*Real.sqrt m*L^(2*j+1))≤P)
    (hGuard : Real.log L+j*(2*Real.log C+2*Real.log L+2*Real.log (1/theta))≤R) :
    -(A+R)≤Real.log (b*P) := by
  have hM := Real.log_le_log (show 0<theta^(2*j)/(C^(2*j)*Real.sqrt m*L^(2*j+1)) by positivity) hMom
  rw [Real.log_div (Real.rpow_pos_of_pos ht _).ne' (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hc _).ne' (Real.sqrt_pos.mpr hm).ne',
      Real.log_rpow ht, Real.log_rpow hc, Real.log_rpow hL,Real.log_sqrt hm.le] at hM
  have hbL := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hm) (Real.exp_pos _)) hLarge
  rw [Real.log_mul (Real.sqrt_pos.mpr hm).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hm.le,Real.log_exp] at hbL
  rw [one_div,Real.log_inv] at hGuard
  rw [Real.log_mul hb.ne' hP.ne']
  linarith only [hM,hbL,hGuard]

/-- The dyadic extraction of (90), for any nonincreasing sequence of
positive convolution energies with the right first term. -/
theorem choose_small_doubling_from_dyadic_energy (Pi : ℕ→ℝ) (b R : ℝ) (J : ℕ)
    (hb : 0<b) (hR : 0<R) (hJ : 0<J)
    (hpos : ∀ j, 0<Pi j) (hanti : Antitone Pi) (h1 : Pi 1=1/b)
    (hEnd : -(2*R*(J:ℝ))≤Real.log (b*Pi (2^J))) :
    ∃ i<J, let j := 2^i
      1≤j ∧ 1≤Pi j/Pi (2*j) ∧
      Real.log (2*(Pi j/Pi (2*j)))≤Real.log 2+2*R ∧
      Real.exp (-(2*R*(J:ℝ)))≤b*Pi j ∧ b*Pi j≤1 := by
  let F : ℕ→ℝ := fun i => Pi (2^i)
  have hStart : F 0=1/b := by simpa only [F,pow_zero] using h1
  have hdiff : Real.log (F 0)-Real.log (F J)≤(J:ℝ)*(2*R) := by
    rw [Real.log_mul hb.ne' (hpos _).ne'] at hEnd
    rw [hStart,one_div,Real.log_inv]
    linarith only [hEnd]
  obtain ⟨i,hi,hiR⟩ := exists_small_log_ratio J hJ F (fun _ => hpos _) (2*R) hdiff
  let j := (2:ℕ)^i
  have hj : 1≤j := one_le_pow₀ (by decide : (1:ℕ)≤2)
  have hj2 : (2:ℕ)^(i+1)=2*j := by dsimp [j]; rw [pow_succ,mul_comm]
  have hRatio : 1≤Pi j/Pi (2*j) :=
    (one_le_div (hpos _)).mpr (hanti (by omega))
  have hor : 0<Pi j/Pi (2*j) := zero_lt_one.trans_le hRatio
  have hz : Real.log (2*(Pi j/Pi (2*j)))≤Real.log 2+2*R := by
    rw [Real.log_mul (by norm_num) hor.ne']
    have ht : Real.log (Pi j/Pi (2*j))≤2*R := by
      simpa only [F,j,hj2] using hiR
    linarith only [ht]
  have hpow : j≤2^J := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hi.le
  have hmass : Real.exp (-(2*R*(J:ℝ)))≤b*Pi j := by
    have h := Real.exp_le_exp.mpr hEnd
    rw [Real.exp_log (mul_pos hb (hpos _))] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hanti hpow) hb.le)
  have hmax : b*Pi j≤1 := by
    have h := mul_le_mul_of_nonneg_left (hanti hj) hb.le
    rw [h1,mul_one_div_cancel hb.ne'] at h
    exact h
  exact ⟨i,hi,hj,hRatio,hz,hmass,hmax⟩

end GoldbachWork

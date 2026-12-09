import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.DyadicScale
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.DyadicEnergySelection
namespace GoldbachWork

theorem half_le_log_two : (1:ℝ)/2≤Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,Real.log_inv] at hh
  linarith only [hh]

theorem log_two_le_one : Real.log 2≤1 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [hh]

/-- The finite budget of the dyadic choice (88) and the size lower bound
after assuming a violation of the desired signed count. -/
theorem appC_dyadic_parameters
    (lam η U C L θ : ℝ) (hlam : 4≤lam) (hell : 1≤Real.log lam)
    (hη : 0<η) (hηsmall : η≤1/6) (hC : 1≤C) (hL : 1≤L)
    (hθ : 0<θ) (hθ1 : θ≤1)
    (hUL : Real.log L + Real.log (1/θ) ≤ U) (hU : 1≤U) :
    let S := Real.sqrt (lam/Real.log lam)
    let R := η*S
    let C0 := 3+2*Real.log C
    let a := η/(8*C0)
    let x := a*S/U
    let J := ⌊Real.log (8*x)/Real.log 2⌋₊
    let A := R*(J:ℝ)
    1≤x →
    3≤J ∧ R≤A ∧ A≤η*S*Real.log lam ∧ A≤lam/6 ∧
    U≤η*S*Real.log lam ∧
    Real.log L + ((2:ℝ)^J)*(2*Real.log C+2*Real.log L+2*Real.log (1/θ))≤R ∧
    R*(1+Real.log x)≤A ∧ S^2*Real.log lam=lam ∧
    (∀ z : ℝ, 0≤z → 1≤R → z≤Real.log 2+2*R →
      z≤3*R ∧ z*Real.log (2+z)≤3*R*Real.log lam) := by
  intro S R C0 a x J A hx
  have hlam0 : 0<lam := by linarith only [hlam]
  have hell0 : 0<Real.log lam := by linarith only [hell]
  have hS0 : 0<S := Real.sqrt_pos.mpr (div_pos hlam0 hell0)
  have hR0 : 0<R := mul_pos hη hS0
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have hlogL : 0≤Real.log L := Real.log_nonneg hL
  have hlogθ : 0≤Real.log (1/θ) := Real.log_nonneg
    ((le_div_iff₀ hθ).2 (by simpa using hθ1))
  have hC0 : 3≤C0 := by dsimp only [C0]; linarith only [hlogC]
  have hC00 : 0<C0 := by linarith only [hC0]
  have hU0 : 0<U := by linarith only [hU]
  have ha0 : 0<a := div_pos hη (by positivity)
  have hSsq : S^2*Real.log lam=lam := by
    change (Real.sqrt (lam/Real.log lam))^2*Real.log lam=lam
    rw [Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hell0.ne'
  obtain ⟨hJ3,hJpow,hJx⟩ := dyadic_log_window x hx
  change (2:ℝ)^J≤8*x at hJpow
  change 1+Real.log x≤(J:ℝ) at hJx
  have h8 : (8*x)*(C0*U)=R := by
    dsimp only [x,a,R]
    field_simp [hC00.ne',hU0.ne']
  have hCU : 1≤C0*U := by
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hC0]) hU
  have h8R : 8*x≤R := by
    calc
      _ ≤ (8*x)*(C0*U) := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hCU (show 0≤8*x by linarith only [hx])
      _ = R := h8
  have hRS : R≤S := by
    change η*S≤S
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show η≤1 by linarith only [hηsmall]) hS0.le
  have hSlog : S*Real.log lam≤lam := by
    have hll : Real.log lam≤lam := by
      have hh := Real.log_le_sub_one_of_pos hlam0
      linarith only [hh]
    have hs1 : 1≤S := by
      change 1≤Real.sqrt (lam/Real.log lam)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        ((one_le_div hell0).2 hll)
    have hh := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hS0.le hell0.le)
    nlinarith only [hh,hSsq]
  have hS2 : S≤Real.sqrt lam := by
    change Real.sqrt (lam/Real.log lam)≤Real.sqrt lam
    exact Real.sqrt_le_sqrt (div_le_self hlam0.le hell)
  have hPlog := Real.log_le_log (show 0<(2:ℝ)^J by positivity) (hJpow.trans (h8R.trans (hRS.trans hS2)))
  rw [Real.log_pow,Real.log_sqrt hlam0.le] at hPlog
  have hJle : (J:ℝ)≤Real.log lam := by
    have hh := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg J : (0:ℝ)≤J)
    linarith only [hPlog,hh]
  have hJ1 : (1:ℝ)≤J := by exact_mod_cast (show 1≤J by omega)
  have hAR : R≤A := by
    change R≤R*(J:ℝ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ1 hR0.le
  have hAell : A≤η*S*Real.log lam := mul_le_mul_of_nonneg_left hJle hR0.le
  have hAsmall : A≤lam/6 := hAell.trans (by
    have h1 := mul_le_mul_of_nonneg_left hSlog hη.le
    have h2 := mul_le_mul_of_nonneg_right hηsmall hlam0.le
    nlinarith only [h1,h2])
  have hUell : U≤η*S*Real.log lam := by
    have hUa := (one_le_div hU0).1 hx
    have hac : a≤η := by
      change η/(8*C0)≤η
      exact div_le_self hη.le (by linarith only [hC0])
    calc
      _ ≤ a*S := hUa
      _ ≤ η*S := mul_le_mul_of_nonneg_right hac hS0.le
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hell hR0.le
  refine ⟨hJ3,hAR,hAell,hAsmall,hUell,?_,mul_le_mul_of_nonneg_left hJx hR0.le,hSsq,?_⟩
  · have hj1 : (1:ℝ)≤(2:ℝ)^J := one_le_pow₀ (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hj1 hlogL
    have h2 : 2*Real.log C+3*Real.log L+2*Real.log (1/θ)≤C0*U := by
      have hCL := mul_le_mul_of_nonneg_right hU (show 0≤2*Real.log C by positivity)
      dsimp only [C0]
      nlinarith only [hCL,hUL,hlogθ]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(2:ℝ)^J by positivity)
    have h4 := mul_le_mul_of_nonneg_right hJpow (show 0≤C0*U by positivity)
    nlinarith only [h1,h3,h4,h8]
  · intro z hz hR hzR
    have hz3 : z≤3*R := by linarith only [hzR,log_two_le_one,hR]
    have hSlam : S≤lam/2 := by
      have hsq : Real.sqrt lam^2=lam := Real.sq_sqrt hlam0.le
      have h4 := mul_nonneg (show 0≤Real.sqrt lam by positivity)
        (show 0≤Real.sqrt lam-2 by
          have hh := Real.sqrt_le_sqrt hlam
          rw [show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hh
          linarith only [hh])
      nlinarith only [hS2,hsq,h4]
    have hzlam : 2+z≤lam := by
      have hηS := mul_le_mul_of_nonneg_right hηsmall hS0.le
      change η*S≤(1/6:ℝ)*S at hηS
      change z≤3*(η*S) at hz3
      nlinarith only [hlam,hηS,hz3,hSlam]
    have hzL := Real.log_le_log (show 0<2+z by linarith only [hz]) hzlam
    have hzL0 := Real.log_nonneg (show 1≤2+z by linarith only [hz])
    exact ⟨hz3,mul_le_mul hz3 hzL hzL0 (by positivity)⟩

end GoldbachWork

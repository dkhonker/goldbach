import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork

/-- The radix can be chosen as a power of two within a factor two of d^(1/4). -/
theorem choose_fourth_root_radix (d : ℝ) (hd : 1<d) :
    ∃ k : ℕ, d^(1/4:ℝ)≤(2:ℝ)^k ∧ (2:ℝ)^k≤2*d^(1/4:ℝ) := by
  have hd0 : 0<d := zero_lt_one.trans hd
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  let z := Real.log d/(4*Real.log 2)
  have hz : 0≤z := div_nonneg (Real.log_pos hd).le (by positivity)
  let k := ⌈z⌉₊
  have hk1 : z≤(k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ)<z+1 := Nat.ceil_lt_add_one hz
  have hzeq : z*Real.log 2=(1/4)*Real.log d := by
    dsimp [z]
    field_simp
  refine ⟨k,?_,?_⟩
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hd0 _) (by positivity)).1
    rw [Real.log_rpow hd0,Real.log_pow,← hzeq]
    exact mul_le_mul_of_nonneg_right hk1 hl.le
  · apply (Real.log_le_log_iff (by positivity)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd0 _))).1
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.rpow_pos_of_pos hd0 _).ne',
      Real.log_rpow hd0,Real.log_pow,←hzeq]
    have hh := mul_le_mul_of_nonneg_right hk2.le hl.le
    linarith only [hh]

/-- Numerical growth window for the smoothed law. A larger absolute
starting constant is allowed and keeps the proof elementary. -/
theorem smoothing_counts (D : ℝ) (hD : (10:ℝ)^50≤D) :
    let d := 400*D
    let ell := ⌈100*d*Real.log d⌉₊
    let m := ⌈d^4⌉₊
    0<ell ∧ 0<m ∧ (ell:ℝ)+1≤D^8 ∧
      d*Real.log ((ell:ℝ)+1)/(ell:ℝ)≤1/32 ∧
      (m:ℝ)*(ell:ℝ)≤D^8 ∧ Real.log ((m:ℝ)*(ell:ℝ))≤6*Real.log d := by
  intro d ell m
  have hD0 : 0<D := (by positivity : (0:ℝ)<10^50).trans_le hD
  have hDbig : (10:ℝ)^12≤D := (by norm_num : (10:ℝ)^12≤10^50).trans hD
  have hd0 : 0<d := by dsimp [d]; positivity
  have hdBig : (10:ℝ)^48≤d := by
    have hh : (10:ℝ)^48≤D := (by norm_num : (10:ℝ)^48≤10^50).trans hD
    change (10:ℝ)^48≤400*D
    linarith only [hh,hD0]
  have hd1 : 1<d := (by norm_num : (1:ℝ)<10^48).trans_le hdBig
  have hLd : 1≤Real.log d := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_one_lt_three.le.trans
      (by norm_num : (3:ℝ)≤10^48)).trans hdBig)
  have hdlog : 1≤d*Real.log d := one_le_mul_of_one_le_of_one_le hd1.le hLd
  have hdn : Real.log d≤d := by linarith [Real.log_le_sub_one_of_pos hd0]
  let q := d^(1/4:ℝ)
  have hq0 : 0<q := Real.rpow_pos_of_pos hd0 _
  have hq4 : q^4=d := by
    dsimp [q]
    rw [←Real.rpow_mul_natCast hd0.le]
    norm_num
  have hqBig : (10:ℝ)^12≤q := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hq0.le
    rw [hq4]
    norm_num at hdBig ⊢
    exact hdBig
  have hlogq : Real.log d≤4*q := by
    have h := Real.log_le_rpow_div hd0.le (by norm_num : (0:ℝ)<1/4)
    convert h using 1 <;> ring
  have heLo : 100*d*Real.log d≤(ell:ℝ) := Nat.le_ceil _
  have heHi : (ell:ℝ)<100*d*Real.log d+1 := Nat.ceil_lt_add_one (by positivity)
  have hmLo : d^4≤(m:ℝ) := Nat.le_ceil _
  have hmHi : (m:ℝ)<d^4+1 := Nat.ceil_lt_add_one (by positivity)
  have he0 : (0:ℝ)<ell := (by positivity : 0<100*d*Real.log d).trans_le heLo
  have hm0 : (0:ℝ)<m := (by positivity : 0<d^4).trans_le hmLo
  have he2 : (ell:ℝ)+1≤d^3 := by
    have h₁ := mul_le_mul_of_nonneg_left hdn (by positivity : 0≤100*d)
    have hd101 : 101≤d := (by norm_num : (101:ℝ)≤10^48).trans hdBig
    have h₂ := mul_le_mul_of_nonneg_right hd101 (sq_nonneg d)
    have h₃ : 2≤d^2 := by nlinarith only [hd101]
    nlinarith only [heHi,h₁,h₂,h₃]
  have hEL : Real.log ((ell:ℝ)+1)≤3*Real.log d := by
    have hh := Real.log_le_log (by positivity : 0<(ell:ℝ)+1) he2
    rw [Real.log_pow] at hh
    simpa using hh
  have hcut : d*Real.log ((ell:ℝ)+1)/(ell:ℝ)≤1/32 := by
    apply (div_le_iff₀ he0).2
    have hh := mul_le_mul_of_nonneg_left hEL hd0.le
    linarith only [heLo,hh,he0]
  have hq808 : 808*q≤d := by
    rw [← hq4]
    have hq3 : 808≤q^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10^12) hqBig 3
      norm_num at h
      linarith only [h]
    have h := mul_le_mul_of_nonneg_right hq3 hq0.le
    nlinarith only [h]
  have hml : (m:ℝ)*(ell:ℝ)≤d^6 := by
    have hm2 : (m:ℝ)≤2*d^4 := by
      have hh : 1≤d^4 := one_le_pow₀ hd1.le
      linarith only [hmHi,hh]
    have he101 : (ell:ℝ)≤101*d*Real.log d := by linarith only [heHi,hdlog]
    calc
      _ ≤ (2*d^4)*(101*d*Real.log d) := mul_le_mul hm2 he101 he0.le (by positivity)
      _ = 202*d^5*Real.log d := by ring
      _ ≤ 202*d^5*(4*q) := mul_le_mul_of_nonneg_left hlogq (by positivity)
      _ = d^5*(808*q) := by ring
      _ ≤ d^5*d := mul_le_mul_of_nonneg_left hq808 (by positivity)
      _ = _ := by ring
  have hdD : d^6≤D^8 := by
    have hD2 : (400:ℝ)^6≤D^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10^12) hDbig 2
      norm_num at h ⊢
      linarith only [h]
    change (400*D)^6≤_
    calc
      _ = D^6*(400:ℝ)^6 := by ring
      _ ≤ D^6*D^2 := mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = _ := by ring
  have heD : (ell:ℝ)+1≤D^8 := by
    have hh : d^3≤d^6 := by
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) hd1.le) (by positivity : 0≤d^3)
      nlinarith only [h]
    exact he2.trans (hh.trans hdD)
  refine ⟨Nat.cast_pos.mp he0,Nat.cast_pos.mp hm0,heD,hcut,hml.trans hdD,?_⟩
  have h := Real.log_le_log (mul_pos hm0 he0) hml
  rw [Real.log_pow] at h
  simpa using h

end GoldbachWork

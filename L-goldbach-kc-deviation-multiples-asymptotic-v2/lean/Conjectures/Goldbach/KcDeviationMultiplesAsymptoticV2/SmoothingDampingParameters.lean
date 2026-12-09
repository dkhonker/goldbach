import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SmoothingParameters
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork

/-- The exact narrow width and sufficient suppression of the complement.
A large fixed starting scale lets the proof use only elementary powers. -/
theorem narrow_width_and_damping (d g : ℝ) (hd : (10:ℝ)^48≤d)
    (hglo : d^(1/4:ℝ)≤g) (hghi : g≤2*d^(1/4:ℝ)) :
    let r := ⌈400*d⌉₊
    let m := ⌈d^4⌉₊
    let eps := 1/(100*g*((r:ℝ)+2))
    0≤eps ∧ eps≤1/8 ∧ eps^2<1 ∧
      g*((r:ℝ)+1)*eps≤1/8 ∧
      21*d*Real.log d+Real.log 2≤2*(m:ℝ)*eps^2 := by
  intro r m eps
  have hd0 : 0<d := (by positivity : (0:ℝ)<10^48).trans_le hd
  have hd1 : 1≤d := (by norm_num : (1:ℝ)≤10^48).trans hd
  let q := d^(1/4:ℝ)
  have hq0 : 0<q := Real.rpow_pos_of_pos hd0 _
  have hq4 : q^4=d := by
    dsimp [q]
    rw [←Real.rpow_mul_natCast hd0.le]
    norm_num
  have hqBig : (10:ℝ)^12≤q := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hq0.le
    rw [hq4]
    norm_num at hd ⊢
    exact hd
  have hq1 : 1≤q := (by norm_num : (1:ℝ)≤10^12).trans hqBig
  have hg1 : 1≤g := hq1.trans hglo
  have hg0 : 0<g := zero_lt_one.trans_le hg1
  have hlogq : Real.log d≤4*q := by
    have h := Real.log_le_rpow_div hd0.le (by norm_num : (0:ℝ)<1/4)
    convert h using 1 <;> ring
  have hrhi : (r:ℝ)<400*d+1 := Nat.ceil_lt_add_one (by positivity)
  have hr : (r:ℝ)+2≤401*d := by
    have hh : 3≤d := (by norm_num : (3:ℝ)≤10^48).trans hd
    linarith only [hh,hrhi]
  have hm : d^4≤(m:ℝ) := Nat.le_ceil _
  let den := 100*g*((r:ℝ)+2)
  have hden : 0<den := by dsimp [den]; positivity
  have hdenLo : 8≤den := by
    have hr0 : (0:ℝ)≤r := Nat.cast_nonneg _
    have hr2 : (2:ℝ)≤(r:ℝ)+2 := by linarith only [hr0]
    have hh := mul_le_mul hr2 hg1 (show (0:ℝ)≤1 by norm_num) (by positivity : (0:ℝ)≤r+2)
    dsimp [den]
    nlinarith only [hh]
  have he0 : 0≤eps := (div_pos zero_lt_one hden).le
  have he8 : eps≤1/8 := one_div_le_one_div_of_le (by norm_num) hdenLo
  refine ⟨he0,he8,?_ ,?_ ,?_⟩
  · have h := pow_le_pow_left₀ he0 he8 2
    norm_num at h
    linarith only [h]
  · change (g*((r:ℝ)+1))*(1/den)≤1/8
    rw [mul_one_div]
    apply (div_le_iff₀ hden).2
    dsimp [den]
    have hh := mul_le_mul_of_nonneg_left (show (0:ℝ)≤r by positivity) hg0.le
    nlinarith only [hh,hg0]
  · have hdenHi : den ≤ 80200*d*q := by
      dsimp [den]
      have hh := mul_le_mul hghi hr (by positivity : (0:ℝ)≤r+2)
        (by positivity : (0:ℝ)≤2*q)
      linarith only [hh]
    have hlog2 : Real.log 2≤1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [hh]
    have hdq : 1≤d*q := one_le_mul_of_one_le_of_one_le hd1 hq1
    have hlead : 21*d*Real.log d+Real.log 2≤85*d*q := by
      have h := mul_le_mul_of_nonneg_left hlogq (by positivity : 0≤21*d)
      linarith only [h,hlog2,hdq]
    have hscale : 85*(80200:ℝ)^2≤2*q := by norm_num at hqBig ⊢; linarith only [hqBig]
    change 21*d*Real.log d+Real.log 2≤2*(m:ℝ)*(1/den)^2
    rw [div_pow,one_pow,mul_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hden)).2
    calc
      _ ≤ (85*d*q)*(80200*d*q)^2 :=
        mul_le_mul hlead (pow_le_pow_left₀ hden.le hdenHi 2) (sq_nonneg _) (by positivity)
      _ = (d^3*q^3)*(85*80200^2) := by ring
      _ ≤ (d^3*q^3)*(2*q) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 2*d^4 := by
        have he : (d^3*q^3)*(2*q)=2*d^3*q^4 := by ring
        rw [he,hq4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

end GoldbachWork

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
namespace GoldbachWork

private theorem one_half_le_log_two_local : (1:ℝ)/2≤Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,Real.log_inv] at h
  linarith only [h]

/-- Round an exponent count up to a dyadic index. The slightly relaxed
constant 4 replaces 3 in the paper, still yielding ≤288 D log n <400 D log n. -/
theorem entropy_dyadic_rounding (n : ℕ) (hn : 2≤n) (D : ℝ)
    (hD : 0<D) (hlogD : 1≤Real.log D) (hnD : (n:ℝ)≤D^8) :
    ∃ j : ℕ, n≤2^j ∧ (j:ℝ)≤4*Real.log (n:ℝ) ∧
      (1+6*(1/(2000*Real.log D)))^j≤2 := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith only [hn2]
  have ht := one_half_le_log_two_local
  have ht0 : 0<Real.log 2 := by linarith only [ht]
  have hln : (1:ℝ)/2≤Real.log (n:ℝ) := ht.trans (Real.log_le_log (by norm_num) hn2)
  let J := ⌈Real.log (n:ℝ)/Real.log 2⌉₊
  have hJlo : Real.log (n:ℝ)/Real.log 2≤(J:ℝ) := Nat.le_ceil _
  have hJhi : (J:ℝ)<Real.log (n:ℝ)/Real.log 2+1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hln]) ht0.le)
  have hdiv : Real.log (n:ℝ)/Real.log 2≤2*Real.log (n:ℝ) := by
    apply (div_le_iff₀ ht0).2
    have h := mul_le_mul_of_nonneg_right ht (show 0≤2*Real.log (n:ℝ) by linarith only [hln])
    linarith only [h]
  have hj1 : (J:ℝ)≤4*Real.log (n:ℝ) := by linarith only [hJhi,hdiv,hln]
  have hlnD := Real.log_le_log hn0 hnD
  rw [Real.log_pow] at hlnD
  norm_num at hlnD
  have hj2 : (J:ℝ)≤17*Real.log D := by linarith only [hJhi,hdiv,hlnD,hlogD]
  have hnJ : (n:ℝ)≤(2:ℝ)^J := by
    apply (Real.log_le_log_iff hn0 (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ ht0).mp hJlo
  refine ⟨J,by exact_mod_cast hnJ,hj1,?_⟩
  let e := (1:ℝ)/(2000*Real.log D)
  have hD0 : 0<Real.log D := by linarith only [hlogD]
  have he : 0<e := by dsimp [e]; positivity
  have hSmall : (J:ℝ)*(6*e)≤Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hj2 (show 0≤6*e by positivity)
    have hf : 17*Real.log D*(6*e)=102/2000 := by dsimp [e]; field_simp <;> norm_num
    rw [hf] at hm
    linarith only [hm,ht]
  change (1+6*e)^J≤2
  calc
    _ ≤ (Real.exp (6*e))^J := pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp (6*e)) _
    _ = Real.exp ((J:ℝ)*(6*e)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hSmall
    _ = _ := Real.exp_log (by norm_num)

end GoldbachWork

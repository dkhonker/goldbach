module
public import RhMassEnergy
public import SideTail.LogCertificate
@[expose] public section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy
private theorem tangent_coeff : (10/7:ℝ)*exp (-0.7)≤0.71 := by
  have h0 := upper_log_certificate 0 (7/10) (1000/497) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
  have hlog : Real.log (1000/497:ℝ)≤0.7 := by norm_num at h0 ⊢;exact h0
  have h := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1000/497)).mp hlog
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

private theorem log_seven_tenths : Real.log (0.7:ℝ)≤ -0.352 := by
  have h:=lower_log_certificate 0 (352/1000) (10/7) (by norm_num) (by norm_num) (by norm_num [expPoly])
  have h' : (0.352:ℝ) ≤ Real.log (10/7:ℝ) := by norm_num at h ⊢;exact h
  rw [show (0.7:ℝ)=(10/7:ℝ)⁻¹ by norm_num,Real.log_inv];linarith

/-- The tangent at t=0.7 captures a rigorously negative correction to the
Laplace second moment; dropping the negative part gives the weaker 0.51. -/
private theorem point_tangent (N : ℝ) (hN : 0<N) (n : ℕ) (hn : 0<n) :
    Λ n^2*exp (-2*n/N) ≤ (Real.log N-1.78)*(Λ n*exp (-(2/N))^n) +
      0.71*(Λ n*exp (-(1/N))^n) := by
  let t:ℝ := (n:ℝ)/N
  have ht : 0<t:=by dsimp [t];positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0<t/0.7 by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at hlog
  have lt' : Real.log t+1.78 ≤ (10/7:ℝ)*(t-0.7+1) := by
    calc _ ≤ (t/0.7-1)+Real.log 0.7+1.78 := by linarith only [hlog]
         _ ≤ (t/0.7-1)+(-0.352)+1.78 := by linarith only [log_seven_tenths]
         _ ≤ _ := by ring_nf;norm_num
  have le' : Real.log t+1.78 ≤ (10/7:ℝ)*exp (t-0.7) :=
    lt'.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-0.7)) (by norm_num))
  have hterm : (Real.log t+1.78)*exp (-2*t)≤0.71*exp (-t) := by
    calc _ ≤ ((10/7:ℝ)*exp (t-0.7))*exp (-2*t) := mul_le_mul_of_nonneg_right le' (exp_pos _).le
         _ = ((10/7:ℝ)*exp (-0.7))*exp (-t) := by rw [mul_assoc,mul_assoc,←exp_add,←exp_add];congr 2;ring
         _ ≤ _ := mul_le_mul_of_nonneg_right tangent_coeff (exp_pos _).le
  have hsplit : (Λ n:ℝ)≤Real.log N+Real.log t := by
    dsimp only [t];rw [Real.log_div (by positivity) hN.ne'];linarith [vonMangoldt_le_log (n:=n)]
  have hmul := mul_le_mul_of_nonneg_right hsplit (exp_pos (-2*t)).le
  have hsingle : Λ n*exp (-2*t)≤(Real.log N-1.78)*exp (-2*t)+0.71*exp (-t) := by linarith only [hmul,hterm]
  have h := mul_le_mul_of_nonneg_left hsingle (vonMangoldt_nonneg (n:=n))
  rw [←exp_nat_mul,←exp_nat_mul]
  rw [show (n:ℝ)*(-(2/N)) = -2*t by dsimp [t];ring,
      show (n:ℝ)*(-(1/N)) = -t by dsimp [t];ring,
      show -2*(n:ℝ)/N = -2*t by dsimp [t];ring]
  linarith

private theorem weight_eq_amp {N K : ℝ} (hN : 0<N) (hK : 0<K) (M : ℕ) :
    weighted (fun n => Λ n) M (exp (-(K/N))) = ∑ n∈range (M+1),amp (N/K) n := by
  rw [sum_range_succ']
  simp only [amp,show (Λ 0:ℝ)=0 by simp,zero_mul,add_zero]
  unfold weighted
  apply sum_congr rfl;intro i _
  congr 1;rw [←Real.exp_nat_mul];congr 1;field_simp

theorem energy_range_tangent_497 (rh : RiemannHypothesis)
    {N : ℝ} (hlo : 2*10^18≤N) (hhi : N≤10^20) (M : ℕ) :
    ∑ i∈range M,Λ (i+1)^2*exp (-2*((i+1:ℕ):ℝ)/N) ≤ 0.497*N*Real.log N := by
  have hN : 0<N:=lt_of_lt_of_le (by norm_num) hlo
  have hlog0 : 2≤Real.log N := (Real.le_log_iff_exp_le hN).mpr (by
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2,hlo])
  have hh := upper_log_certificate 2 (35/100) 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
  have hlog1 : Real.log N≤47 := (Real.log_le_log hN hhi).trans (by
    rw [Real.log_pow];norm_num at hh ⊢;linarith)
  have hsum:=sum_le_sum (s:=range M) (fun i _ => point_tangent N hN (i+1) (by omega))
  simp only [sum_add_distrib,←mul_sum] at hsum
  change _ ≤ (Real.log N-1.78)*weighted (fun n => Λ n) M (exp (-(2/N)))+
    0.71*weighted (fun n => Λ n) M (exp (-(1/N))) at hsum
  rw [weight_eq_amp hN (by norm_num : (0:ℝ)<2),weight_eq_amp hN (by norm_num : (0:ℝ)<1),div_one] at hsum
  have h1:=finite_mass_one_point_one (X:=N/2) rh (by linarith) (by linarith) (M+1)
  have h2:=finite_mass_one_point_one (X:=N) rh (by linarith) hhi (M+1)
  have h3:=mul_le_mul_of_nonneg_left h1 (show 0≤Real.log N-1.78 by linarith)
  have h4:=mul_le_mul_of_nonneg_left hlog1 hN.le
  nlinarith only [hsum,h2,h3,h4,hN.le]
#print axioms energy_range_tangent_497
end GoldbachEnergy

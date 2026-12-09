module
public import RhMassBudget
public import SideTail.SharpMoment
@[expose] public section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy
/- Weight comparison adapted from the pinned original SharpMoment source. -/
private theorem weight_point_rh (N : ℝ) (hN : 0<N) (n : ℕ) (hn : 0<n) :
    Λ n^2*exp (-2*n/N) ≤ Real.log N*(Λ n*exp (-(2/N))^n) +
      0.14*(Λ n*exp (-(1/N))^n) := by
  let t := (n:ℝ)/N
  have ht : 0<t := by dsimp [t]; positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  dsimp only [t] at hlog
  rw [Real.log_div (by positivity) hN.ne'] at hlog
  have hΛ : (Λ n:ℝ) ≤ Real.log N + (t-1) := by dsimp [t]; linarith [vonMangoldt_le_log (n := n)]
  have he2 : exp (-2) ≤ (0.14:ℝ) := by
    rw [Real.exp_neg,show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul,inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) (show (2.7:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 2]
  have hlin : t-1 ≤ exp (t-2) := by linarith [Real.add_one_le_exp (t-2)]
  have he : (t-1)*exp (-2*t) ≤ 0.14*exp (-t) := by
    calc _ ≤ exp (t-2)*exp (-2*t) := mul_le_mul_of_nonneg_right hlin (exp_pos _).le
         _ = exp (-2)*exp (-t) := by rw [← exp_add,← exp_add]; congr 1; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right he2 (exp_pos _).le
  have h1 : Λ n*exp (-2*t) ≤ Real.log N*exp (-2*t)+0.14*exp (-t) := by
    linarith [mul_le_mul_of_nonneg_right hΛ (exp_pos (-2*t)).le]
  have hmul := mul_le_mul_of_nonneg_left h1 (vonMangoldt_nonneg (n := n))
  rw [← exp_nat_mul,← exp_nat_mul]
  rw [show (n:ℝ)*(-(2/N)) = -2*t by dsimp [t]; ring,
    show (n:ℝ)*(-(1/N)) = -t by dsimp [t]; ring,
    show -2*(n:ℝ)/N = -2*t by dsimp [t]; ring]
  linarith

private theorem weighted_is_amp {N K : ℝ} (hN : 0<N) (hK : 0<K) (M : ℕ) :
    weighted (fun n => Λ n) M (exp (-(K/N))) = ∑ n∈range (M+1),amp (N/K) n := by
  rw [sum_range_succ']
  simp only [amp,show (Λ 0 : ℝ)=0 by simp,zero_mul,add_zero]
  unfold weighted
  apply sum_congr rfl
  intro i _
  congr 1
  rw [←Real.exp_nat_mul]
  congr 1
  field_simp <;> ring

/-- A much smaller energy allowance than 0.705, for this bounded low strip only.
The only analytic assumption is the same official RH already used by circle major arcs. -/
theorem energy_range_rh_first_moment (rh : RiemannHypothesis)
    {N : ℝ} (hlo : 2*10^18≤N) (hhi : N≤10^20) (M : ℕ) :
    ∑ i∈range M,Λ (i+1)^2*exp (-2*((i+1:ℕ):ℝ)/N) ≤ 0.51*N*Real.log N := by
  have hN : 0<N:=lt_of_lt_of_le (by norm_num) hlo
  have hl : 40≤Real.log N := by
    apply (Real.le_log_iff_exp_le hN).mpr
    calc exp 40 = exp 1^40 := by rw [←exp_nat_mul];norm_num
         _ ≤ (2.7182818286:ℝ)^40 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _
         _ ≤ 2*10^18:=by norm_num
         _ ≤ _ := hlo
  have hsum:=Finset.sum_le_sum (s:=range M) (fun i _ => weight_point_rh N hN (i+1) (by omega))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  change _ ≤ Real.log N*weighted (fun n => Λ n) M (exp (-(2/N)))+
    0.14*weighted (fun n => Λ n) M (exp (-(1/N))) at hsum
  rw [weighted_is_amp hN (by norm_num : (0:ℝ)<2),
    weighted_is_amp hN (by norm_num : (0:ℝ)<1),div_one] at hsum
  have h1:=finite_mass_one_point_one (X:=N/2) rh (by linarith) (by linarith) (M+1)
  have h2:=finite_mass_one_point_one (X:=N) rh (by linarith) hhi (M+1)
  have h3:=mul_le_mul_of_nonneg_left h1 (show 0≤Real.log N by linarith)
  have h4:=mul_le_mul_of_nonneg_left hl hN.le
  nlinarith only [hsum,h3,h2,h4,hN.le]
#print axioms energy_range_rh_first_moment
end GoldbachEnergy

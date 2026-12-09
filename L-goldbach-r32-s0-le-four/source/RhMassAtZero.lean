module
public import SideTail.CharacterError
@[expose] public section

open Real Complex Finset TernaryGoldbach TernaryGoldbach.Explicit
namespace GoldbachEnergy

/-- At the trivial modulus and zero frequency the already proved explicit-formula
error controls the positive Laplace first moment used in the L²-energy step. -/
theorem finite_mass_at_zero (rh : RiemannHypothesis) {X : ℝ} (hX : 1≤X)
    (g u : ZeroTiling) (M : ℕ) :
    ∑ n∈range M,amp X n ≤ X + charBudget 1 3 X 0 g u := by
  have hpos : 0<X:=lt_of_lt_of_le zero_lt_one hX
  have hc := principal_wave_error rh hX 0 g u
  have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n:ZMod 1)=1 := by
    rw [show (n:ZMod 1)=1 by exact Subsingleton.elim _ _];exact map_one _
  have eq_wave : Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp X n:ℂ)) 0=
      ((∑' n : ℕ,amp X n : ℝ):ℂ) := by
    simp only [Schar,hone,mul_one,mul_zero,e_zero,Complex.ofReal_tsum]
  have eq_p : principalWave X 1 0=(X:ℂ) := by
    simp [principalWave,hpos.ne']
  rw [eq_wave,eq_p,mul_zero] at hc
  have up : (∑' n : ℕ,amp X n) ≤ X+charBudget 1 3 X 0 g u := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hc
    linarith only [le_abs_self ((∑' n : ℕ,amp X n)-X),hc]
  refine ((amp_summable X hpos).sum_le_tsum _ (fun n _ => ?_)).trans up
  unfold amp
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

#print axioms finite_mass_at_zero
end GoldbachEnergy

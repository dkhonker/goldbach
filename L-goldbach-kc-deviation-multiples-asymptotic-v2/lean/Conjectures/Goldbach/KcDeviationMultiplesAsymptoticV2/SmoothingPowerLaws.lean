import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.VariationalEntropyGrowth
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyUniformUpper
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawAlgebra
namespace GoldbachWork
namespace IntegerLaw
open scoped Pointwise

theorem posPower_fourier (X : IntegerLaw) (n : ℕ) (t : AddCircle (1:ℝ)) :
    (X.posPower n).fourier t=(X.fourier t)^(n+1) := by
  induction n with
  | zero => simp [posPower]
  | succ n ih =>
      change ((X.posPower n).convolve X).fourier t=_
      rw [convolve_fourier,ih]
      exact (pow_succ _ (n+1)).symm

theorem posPower_support_power (X : IntegerLaw) (n : ℕ) :
    (X.posPower n).support=(X.power (n+1)).support := by
  induction n with
  | zero =>
      change X.support=(zeroPoint.convolve X).support
      rw [convolve_support]
      change X.support=0+X.support
      rw [zero_add]
  | succ n ih =>
      change ((X.posPower n).convolve X).support=((X.power (n+1)).convolve X).support
      simp only [convolve_support,ih]

theorem posPower_iterate (X : IntegerLaw) (i j : ℕ) :
    (X.posPower i).posPower j=X.posPower ((i+1)*(j+1)-1) := by
  induction j with
  | zero => simp [posPower]
  | succ j ih =>
      change ((X.posPower i).posPower j).convolve (X.posPower i)=_
      rw [ih,posPower_convolve_add]
      congr 1
      have h : 0<(i+1)*(j+1) := Nat.mul_pos (by omega) (by omega)
      rw [show (i+1)*(j+1+1)=(i+1)*(j+1)+(i+1) from Nat.mul_succ _ _]
      omega

theorem reflect_uniform (A : Finset ℤ) (hA : A.Nonempty) (hN : (-A).Nonempty) :
    (uniform A hA).reflect=uniform (-A) hN := by
  apply eq_of_support_mass
  · exact Finset.image_neg_eq_neg A
  · funext z
    change 1/(A.card:ℝ)=1/((-A).card:ℝ)
    rw [Finset.card_neg]

theorem smoothed_law_entropy_eq (X : IntegerLaw) (A : Finset ℤ)
    (hA : A.Nonempty) (hN : (-A).Nonempty)
    (ell m : ℕ) (hell : 0<ell) (hm : 0<m) :
    (((X.posPower (ell-1)).power m).convolve (uniform (-A) hN)).entropy =
      ((X.posPower (m*ell-1)).convolve (uniform A hA).reflect).entropy := by
  let Y := X.posPower (ell-1)
  have heN := reflect_uniform A hA hN
  rw [←heN]
  change ((Y.power m).convolve (uniform A hA).reflect).entropy=_
  have hm' : m-1+1=m := by omega
  have hell' : ell-1+1=ell := by omega
  have hp := posPower_iterate X (ell-1) (m-1)
  rw [hm',hell',mul_comm ell m] at hp
  change Y.posPower (m-1)=X.posPower (m*ell-1) at hp
  apply entropy_of_same_fourier
  · rw [convolve_support,convolve_support,← hp,posPower_support_power,hm']
  · intro t
    rw [convolve_fourier,convolve_fourier,←hp,posPower_fourier,hm',power_fourier]

theorem posPower_mixed_upper (X : IntegerLaw) (A : Finset ℤ) (hA : A.Nonempty)
    (hXA : X.support⊆A) (n : ℕ) :
    ((X.posPower n).convolve (uniform A hA).reflect).entropy ≤
      Real.log (A.card:ℝ)+X.distance (uniform A hA)+((X.posPower n).entropy-X.entropy) := by
  cases n with
  | zero =>
      simp only [posPower,sub_self,add_zero]
      exact entropy_mixed_upper_from_uniform_distance X A hA hXA
  | succ n =>
      have hp := entropy_increment_diminishes (X.posPower n) X (uniform A hA).reflect
      have hU := entropy_mixed_upper_from_uniform_distance X A hA hXA
      change ((X.posPower (n+1)).convolve (uniform A hA).reflect).entropy-
        (X.convolve (uniform A hA).reflect).entropy ≤ (X.posPower (n+1)).entropy-X.entropy at hp
      linarith only [hp,hU]

end IntegerLaw
end GoldbachWork

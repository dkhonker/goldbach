import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.VariationalEntropyRecurrence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDyadicRounding
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
namespace GoldbachWork
namespace IntegerLaw

theorem posPower_convolve_add (X : IntegerLaw) (i j : ℕ) :
    (X.posPower i).convolve (X.posPower j)=X.posPower (i+j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change (X.posPower i).convolve ((X.posPower j).convolve X)=_
      rw [← convolve_assoc,ih]
      rfl

theorem posPower_entropy_monotone (X : IntegerLaw) : Monotone (fun n => (X.posPower n).entropy) := by
  apply monotone_nat_of_le_succ
  intro n
  exact entropy_le_convolve_right (X.posPower n) X

theorem posGrowth_monotone (X Y : IntegerLaw) : Monotone (X.posGrowth Y) := by
  intro i j hij
  unfold posGrowth
  have hx := posPower_entropy_monotone X hij
  have hy := posPower_entropy_monotone Y hij
  linarith only [hx,hy]

private theorem posGrowth_double (X Y : IntegerLaw) (i : ℕ) (lambda : ℝ)
    (h : (X.posPower i).distance (Y.posPower i)≤X.distance Y+(lambda/2)*X.posGrowth Y i) :
    X.posGrowth Y (i+i+1)≤(1+6*lambda)*X.posGrowth Y i+12*X.distance Y := by
  have hx := entropy_doubling_control (X.posPower i) (Y.posPower i)
  have hy := entropy_doubling_control (Y.posPower i) (X.posPower i)
  rw [posPower_convolve_add] at hx hy
  rw [distance_comm (Y.posPower i) (X.posPower i)] at hy
  unfold posGrowth at h ⊢
  linarith only [hx,hy,h]

/-- Equation (79) for the actual finite integer-law minimizers. Index
n−1 counts the positive power with n independent summands, so n=1
has no growth. The paper's margin d=400D absorbs the ceiling. -/
theorem variational_entropy_growth (A : Finset ℤ) (X Y U : IntegerLaw)
    (hX : X.support=A) (hY : Y.support=A) (D : ℝ) (hD : 0<D)
    (hlogD : 1≤Real.log D)
    (hb : X.distance Y≤3*D)
    (hmin : ∀ P Q : IntegerLaw, P.support=A → Q.support=A →
      X.distance Y+(1/(2000*Real.log D))*(X.distance U+Y.distance U)≤
        P.distance Q+(1/(2000*Real.log D))*(P.distance U+Q.distance U))
    (n : ℕ) (hn : 1≤n) (hnD : (n:ℝ)≤D^8) :
    (X.posPower (n-1)).entropy-X.entropy≤400*D*Real.log (n:ℝ) := by
  by_cases hn1 : n=1
  · simp [hn1,posPower]
  have hn2 : 2≤n := by omega
  let lambda := 1/(2000*Real.log D)
  have hl0 : 0≤lambda := by dsimp [lambda]; positivity
  let G := X.posGrowth Y
  let b := X.distance Y
  let F := fun j : ℕ => G ((2:ℕ)^j-1)
  have hb0 : 0≤b := distance_nonneg X Y
  have hR : 1≤1+6*lambda := by linarith only [hl0]
  have hF0 : F 0=0 := by simp [F,G,posGrowth,posPower]
  have hF (j : ℕ) : F (j+1)≤(1+6*lambda)*F j+12*b := by
    have hpos : 0<(2:ℕ)^j := pow_pos (by decide) _
    have hidx : (2:ℕ)^(j+1)-1 = (2^j-1)+(2^j-1)+1 := by
      rw [pow_succ]; omega
    change G ((2:ℕ)^(j+1)-1)≤_
    rw [hidx]
    exact posGrowth_double X Y _ lambda
      (variational_distance_telescope X Y U A hX hY lambda hl0 hmin _)
  obtain ⟨j,hj,hjlog,hpow⟩ := entropy_dyadic_rounding n hn2 D hD hlogD hnD
  have hFj := entropy_dyadic_iterations F (12*b) (1+6*lambda) (by positivity) hR hF0 hF j
  have h1 : G (n-1)≤F j := posGrowth_monotone X Y (by omega)
  have h2 : 0≤(Y.posPower (n-1)).entropy-Y.entropy := by
    have h := posPower_entropy_monotone Y (Nat.zero_le (n-1))
    exact sub_nonneg.mpr h
  have h3 : (12*b)*(j:ℝ)*(1+6*lambda)^j≤24*b*(j:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hpow
      (show 0≤(12*b)*(j:ℝ) by positivity)
    linarith only [hh]
  have h4 : 24*b*(j:ℝ)≤288*D*Real.log (n:ℝ) := by
    calc
      _ ≤ 24*(3*D)*(j:ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg j : (0:ℝ)≤j)
        linarith only [hh]
      _ ≤ 24*(3*D)*(4*Real.log (n:ℝ)) := mul_le_mul_of_nonneg_left hjlog (by positivity)
      _ = _ := by ring
  have h5 : 288*D*Real.log (n:ℝ)≤400*D*Real.log (n:ℝ) := by
    have hln : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hprod := mul_nonneg hD.le hln
    linarith only [hprod]
  change (X.posPower (n-1)).entropy-X.entropy + ((Y.posPower (n-1)).entropy-Y.entropy)≤F j at h1
  linarith only [h1,h2,hFj,h3,h4,h5]

end IntegerLaw
end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyRuzsaTriangle
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawAlgebra
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyPowers
namespace GoldbachWork
namespace IntegerLaw

theorem distance_triangle (X Y Z : IntegerLaw) :
    X.distance Z≤X.distance Y+Y.distance Z := by
  have h := entropy_ruzsa_triangle X Y Z
  unfold distance
  linarith only [h]

/-- The precise 6d[X;Y] entropy doubling inequality used in the
dyadic entropy recurrence of Lemma 15. -/
theorem entropy_doubling_control (X Y : IntegerLaw) :
    (X.convolve X).entropy-X.entropy≤6*X.distance Y := by
  let V := X.convolve X.reflect
  have hV : V.reflect=V := by
    dsimp [V]
    rw [reflect_convolve,reflect_reflect,convolve_comm]
  have ht := entropy_ruzsa_triangle X V X.reflect
  rw [reflect_reflect,hV,convolve_comm V X] at ht
  have hi := entropy_increment_diminishes X X.reflect X
  rw [convolve_comm X.reflect X] at hi
  change (V.convolve X).entropy-V.entropy ≤ V.entropy-X.reflect.entropy at hi
  rw [entropy_reflect,convolve_comm V X] at hi
  have hh : (X.convolve X).entropy-X.entropy≤3*X.distance X := by
    unfold distance
    change (X.convolve X).entropy-X.entropy≤3*(V.entropy-(X.entropy+X.entropy)/2)
    linarith only [ht,hi]
  have hD := distance_triangle X Y X
  rw [distance_comm Y X] at hD
  linarith only [hh,hD]

noncomputable def growth (X Y : IntegerLaw) (n : ℕ) : ℝ :=
  (X.power n).entropy-X.entropy+((Y.power n).entropy-Y.entropy)

/-- The paper's dyadic recurrence follows from the signed distance
estimate (78); all constant factors here are exact. -/
theorem growth_double_of_distances (X Y : IntegerLaw) (n : ℕ) (lambda b1 : ℝ)
    (h : (X.power n).distance (Y.power n)≤b1+(lambda/2)*X.growth Y n) :
    X.growth Y (2*n) ≤ (1+6*lambda)*X.growth Y n+12*b1 := by
  have hx := entropy_doubling_control (X.power n) (Y.power n)
  have hy := entropy_doubling_control (Y.power n) (X.power n)
  rw [convolve_power_add_entropy] at hx hy
  rw [distance_comm (Y.power n) (X.power n)] at hy
  unfold growth at h ⊢
  rw [two_mul]
  linarith only [hx,hy,h]

end IntegerLaw
end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TupleMoments
namespace GoldbachWork

/-- Incidence can use the j=2 normalized moment in place of the paper's j=1
input. The resulting θ⁻⁴ and L⁵ cost only universal constants after
taking logarithms, so the saving in Proposition 18 is unchanged. -/
theorem incidence_from_second_convolution_moment
    (B : Finset ℤ) (hne : B.Nonempty)
    (θ m L C : ℝ) (hθ : 0<θ) (hm : 0<m) (hL : 0<L) (hC : 0<C)
    (hmoment : θ^4/(Real.sqrt m*L*(C*L^2)^2) ≤ KcFifthLog.tupleMoment B 2) :
    (B.card:ℝ) ≤ C^2*θ⁻¹^4*Real.sqrt m*L^5 := by
  have hb : (0:ℝ)<B.card := by exact_mod_cast hne.card_pos
  have hPi : KcFifthLog.tupleMoment B 2 ≤ 1/(B.card:ℝ) := by
    rw [← KcFifthLog.tupleMoment_one hne]
    exact KcFifthLog.tupleMoment_antitone hne (by decide)
  have hv := (div_le_div_iff₀
      (by positivity : 0<Real.sqrt m*L*(C*L^2)^2) hb).mp (hmoment.trans hPi)
  apply (mul_le_mul_iff_of_pos_left (show 0<θ^4 by positivity)).1
  calc
    θ^4*(B.card:ℝ) ≤ 1*(Real.sqrt m*L*(C*L^2)^2) := hv
    _ = θ^4*(C^2*θ⁻¹^4*Real.sqrt m*L^5) := by
      field_simp [hθ.ne']

end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseOverlap
import Mathlib.Algebra.Order.Floor.Ring
namespace GoldbachWork

/-- The centered representative of an angle modulo one is short when its
unit chord is short, with the exact factor four used in the narrow spectrum. -/
theorem chord_yields_centered_phase (x eps : ℝ)
    (hc : ‖circleMap 0 1 (2*Real.pi*x)-1‖ ≤ 4*eps) :
    ∃ k : ℤ, |x+k|≤eps := by
  let d := ⌊x+1/2⌋
  have hlo : (d:ℝ)≤x+1/2 := Int.floor_le _
  have hhi : x+1/2 < (d:ℝ)+1 := Int.lt_floor_add_one _
  let k : ℤ := -d
  have hk : |x+(k:ℝ)|≤1/2 := by
    rw [abs_le]
    change -(1/2:ℝ)≤x+((-d:ℤ):ℝ) ∧ x+((-d:ℤ):ℝ)≤1/2
    rw [Int.cast_neg]
    constructor <;> linarith only [hlo,hhi]
  have hwrap : circleMap 0 1 (2*Real.pi*(x+k)) = circleMap 0 1 (2*Real.pi*x) := by
    rw [show (2*Real.pi*(x+k)) = (2*Real.pi*x)+(k:ℝ)*(2*Real.pi) by ring]
    exact ((periodic_circleMap 0 1).int_mul k) (2*Real.pi*x)
  have hch := unit_circle_chord_ge_phase (x+k) hk
  rw [hwrap] at hch
  exact ⟨k, by linarith only [hch,hc]⟩

end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseOverlap
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.CenteredBohrPhase
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseCongruence
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
namespace GoldbachWork
open scoped BigOperators

/-- The overlap of two good translates and their phase concentration force
their difference into the narrow Bohr set, for the entire spectrum. -/
theorem bohr_of_shift_overlap {ι Γ : Type}
    (S : Finset ι) (ν : Γ→ℝ) (a b : ℤ) (eps : ℝ) (heps : 0≤eps)
    (p q : ι→ℝ) (f : Γ→ι→ℂ) (v : Γ→ℂ)
    (hp : ∀ i∈S, 0≤p i) (hq : ∀ i∈S, 0≤q i)
    (hcommon : (1:ℝ)/2≤∑ i∈S, min (p i) (q i)) (hunit : ∀ γ, ‖v γ‖=1)
    (ha : ∀ γ, ∑ i∈S, p i*dist (f γ i) (circleMap 0 1 (2*Real.pi*(ν γ*(a:ℝ)))*v γ)^2≤2*eps^2)
    (hb : ∀ γ, ∑ i∈S, q i*dist (f γ i) (circleMap 0 1 (2*Real.pi*(ν γ*(b:ℝ)))*v γ)^2≤2*eps^2) :
    a-b∈realBohr ν eps := by
  intro γ
  let x := 2*Real.pi*(ν γ*(a:ℝ))
  let y := 2*Real.pi*(ν γ*(b:ℝ))
  let u := circleMap 0 1 x * v γ
  let w := circleMap 0 1 y * v γ
  have hd : dist u w≤4*eps :=
    common_mass_forces_phase_closeness S p q (f γ) u w eps heps hp hq hcommon (ha γ) (hb γ)
  have hnorm : ‖w‖=1 := by
    change ‖circleMap 0 1 y * v γ‖=1
    rw [norm_mul,norm_circleMap_zero,hunit,abs_one,mul_one]
  have hpw : circleMap 0 1 (x-y)*circleMap 0 1 y = circleMap 0 1 x := by
    rw [circleMap_zero_mul,one_mul,sub_add_cancel]
  have he : u-w = (circleMap 0 1 (x-y)-1)*w := by
    change circleMap 0 1 x * v γ - circleMap 0 1 y * v γ = _
    rw [sub_mul,one_mul]
    change _ = circleMap 0 1 (x-y)*(circleMap 0 1 y*v γ)-_
    rw [← mul_assoc,hpw]
  rw [dist_eq_norm,he,norm_mul,hnorm,mul_one] at hd
  have hxy : x-y=2*Real.pi*(ν γ*((a-b:ℤ):ℝ)) := by
    dsimp only [x,y]
    push_cast
    ring
  rw [hxy] at hd
  exact chord_yields_centered_phase _ eps hd

end GoldbachWork

module
public import SideProfile.ProfileGeometry
@[expose] public section
/- Locally adapted from pinned ternary-goldbach source, Apache-2.0; namespaced independent cutoff. -/
open Real
noncomputable section
namespace GoldbachEnergy.Profile

/-- Order and radius bounds in square-root coordinates, including the uniform remainder input. -/
theorem geometry_426 {N δ c M : ℝ} {q : ℕ} (hN : 0 < N) (hl : 42.6 ≤ Real.log N)
    (hc : 30 ≤ c) (hc' : c ≤ 70) (order : M=c^2*(Real.log N)^4)
    (hq : 0 < q) (ho : (q:ℝ) ≤ M) (hd : |δ| ≤ N/(M*q)) :
    Real.sqrt q ≤ c*(Real.log N)^2 ∧
    Real.sqrt q * Real.sqrt |δ| * (c*(Real.log N)^2) ≤ Real.sqrt N ∧
    (Real.sqrt q)^2* |δ| *(900*(Real.log N)^4) ≤ N := by
  let L := Real.log N
  have hl' : 0 < L := by dsimp [L]; linarith
  have hlog : 0 < Real.log N := hl'
  have hc0 : 0 < c := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have ts := Real.sq_sqrt hq0.le
  have ds := Real.sq_sqrt (abs_nonneg δ)
  have ns := Real.sq_sqrt hN.le
  rw [order] at ho hd
  have radius := (le_div_iff₀ (by positivity : 0 < c^2*(Real.log N)^4*(q:ℝ))).mp hd
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [ts]; linarith only [ho]
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,ts,ds,ns]; linarith only [radius]
  · have cc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 30) hc 2
    have h := mul_le_mul_of_nonneg_right cc (show 0 ≤ (q:ℝ)* |δ| *(Real.log N)^4 by positivity)
    rw [ts]; linarith only [h,radius]

end GoldbachEnergy.Profile

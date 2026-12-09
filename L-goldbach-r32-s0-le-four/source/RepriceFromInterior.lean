module
public import ExtractCertifiedBox
public import SideTail.LogCertificate
@[expose] public section
open Real
namespace GoldbachEnergy.Profile
noncomputable def factorAt (a c : ℝ) (Q : ℕ) (l : ℝ) :=
  let u := min (c*a^3) (Real.sqrt Q*a)/Real.exp (a/2)
  if l=0 then u else min u (1/(c*a*Real.sqrt l))
noncomputable def principalAt (b q₀ l : ℝ) :=
  min (0.096:ℝ) (b*Real.sqrt (2/q₀)/twistSize l)
theorem price_of_three_caps {a b c q₀ h W l r G F P M : ℝ} {Q m : ℕ}
    (ha : 0≤a) (hc : 0≤c) (hl : 0≤l) (hG : boxProfile Q m h W l r ≤ G)
    (hG0 : 0≤G) (hF : factorAt a c Q l ≤ F) (hP : principalAt b q₀ l ≤ P)
    (hadd : P+0.003+F*G≤M) : profilePrice a b c q₀ Q m h W l r≤M := by
  have hf0 : 0≤factorAt a c Q l := by unfold factorAt;split <;> positivity
  change principalAt b q₀ l+0.003+factorAt a c Q l*boxProfile Q m h W l r ≤ M
  exact (add_le_add (add_le_add hP (le_refl (0.003:ℝ))) ((mul_le_mul_of_nonneg_left hG hf0).trans
    (mul_le_mul_of_nonneg_right hF hG0))).trans hadd
theorem factor_head_cap {a c l Z E : ℝ} {Q : ℕ} (hE : 0<E)
    (hexp : E≤Real.exp (a/2)) (hZ0 : 0≤Z)
    (hZ : c*a^3≤Z ∨ Real.sqrt Q*a≤Z) : factorAt a c Q l≤Z/E := by
  have hz : min (c*a^3) (Real.sqrt Q*a)≤Z :=
    hZ.elim (fun h=>(min_le_left _ _).trans h) (fun h=>(min_le_right _ _).trans h)
  have h := (div_le_div_of_nonneg_right hz (Real.exp_pos _).le).trans
    (div_le_div_of_nonneg_left hZ0 hE hexp)
  unfold factorAt; split
  · exact h
  · exact (min_le_left _ _).trans h
theorem factor_radius_cap {a c l L : ℝ} {Q : ℕ}
    (ha : 0<a) (hc : 0<c) (hL : 0<L) (hL2 : L^2≤l) :
    factorAt a c Q l≤1/(c*a*L) := by
  have hl : 0<l := (sq_pos_of_pos hL).trans_le hL2
  have hs := Real.le_sqrt_of_sq_le hL2
  unfold factorAt;rw [if_neg hl.ne']
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (mul_le_mul_of_nonneg_left hs (mul_nonneg hc.le ha.le)))
theorem principal_scalar_cap {b q₀ l T Z : ℝ} (hb : 0≤b) (hl : 0≤l)
    (hT : 0<T) (hden : T≤1 ∨ T≤6*l) (hZ : Real.sqrt (2/q₀)≤Z) :
    principalAt b q₀ l ≤ b*Z/T := by
  have ha : 6*l≤2*π*l := by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hl]
  have hz1 : 1≤twistSize l := by unfold twistSize;apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (2*π*l)]
  have hz2 : 2*π*l≤twistSize l := by unfold twistSize;apply Real.le_sqrt_of_sq_le;linarith
  have hd : T≤twistSize l := hden.elim (fun h=>h.trans hz1) (fun h=>h.trans (ha.trans hz2))
  exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hb) (hT.trans_le hd).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hb ((Real.sqrt_nonneg _).trans hZ)) hT hd))
#print axioms price_of_three_caps
end GoldbachEnergy.Profile

module
public import RepriceFromInterior
public import SideProfile.ProfileNumbers
@[expose] public section
open Real
namespace GoldbachEnergy.Profile
/-- Above the near-zero rows the old factor is already clipped by the radius.
The new left endpoint changes this clipped bound by only the ratio of the logs. -/
theorem price426_of_radial {q₀ h w l r : ℝ} {Q m : ℕ} (hq : 0<q₀) (hl : 0<l)
    (rad : 1/(30*44.44*Real.sqrt l) ≤
        min (30*44.44^3) (Real.sqrt Q*44.44)/Real.exp (44.44/2))
    (old : profilePrice 44.44 46.052 30 q₀ Q m h w l r ≤ 0.315) :
    profilePrice 42.6 46.052 30 q₀ Q m h w l r ≤ 0.69 := by
  let P := principalAt 46.052 q₀ l+0.003
  let G := boxProfile Q m h w l r
  change P+factorAt 44.44 30 Q l*G ≤ 0.315 at old
  change P+factorAt 42.6 30 Q l*G ≤ 0.69
  have htz : 0≤twistSize l := by unfold twistSize; positivity
  have hp0 : 0≤P := by
    dsimp [P,principalAt];exact add_nonneg (le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) htz)) (by norm_num)
  have hp1 : P≤0.099 := by
    dsimp [P,principalAt]
    linarith only [min_le_left (0.096:ℝ) (46.052*Real.sqrt (2/q₀)/twistSize l)]
  have hfr : factorAt 44.44 30 Q l=1/(30*44.44*Real.sqrt l) := by
    unfold factorAt;rw [if_neg hl.ne',min_eq_right rad]
  have fnew : factorAt 42.6 30 Q l ≤ 1/(30*42.6*Real.sqrt l) := by
    unfold factorAt;rw [if_neg hl.ne'];apply min_le_right
  have hx : 0<Real.sqrt l := Real.sqrt_pos.mpr hl
  have ff : factorAt 42.6 30 Q l ≤ 1.05*factorAt 44.44 30 Q l := by
    rw [hfr];apply fnew.trans
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hx]
  by_cases g : 0≤G
  · have h:=mul_le_mul_of_nonneg_right ff g
    nlinarith only [h,old,hp0]
  · have f0 : 0≤factorAt 42.6 30 Q l := by unfold factorAt; split <;> positivity
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos f0 (le_of_not_ge g))).trans (by linarith only [hp1])
private theorem old_radial_factor {l L Z:ℝ} {Q : ℕ}
    (hL : 0<L) (hZ : 0≤Z) (hx : L^2≤l) (h1 : Z ≤30*44.44^3)
    (h2 : (Z/44.44)^2≤(Q:ℝ)) (budget : 4500000000≤30*44.44*L*Z) :
    1/(30*44.44*Real.sqrt l) ≤ min (30*44.44^3) (Real.sqrt Q*44.44)/Real.exp (44.44/2) := by
  have hs:=Real.le_sqrt_of_sq_le h2
  have hn : Z≤min (30*44.44^3) (Real.sqrt Q*44.44) := le_min h1 ((div_le_iff₀ (by norm_num : (0:ℝ)<44.44)).mp hs)
  have hl := Real.le_sqrt_of_sq_le hx
  have hx' : 0<Real.sqrt l := hL.trans_le hl
  have he : Real.exp (44.44/2) ≤ (4500000000:ℝ) := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4500000000)).mp
    have h := lower_log_certificate 22 (22/100) (4500000000:ℚ) (by norm_num) (by norm_num) (by norm_num [expPoly])
    norm_num at h ⊢;exact h
  have hq : 1/(30*44.44*Real.sqrt l) ≤ Z/4500000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [budget,mul_le_mul_of_nonneg_right hl hZ]
  exact hq.trans ((div_le_div_of_nonneg_left hZ (Real.exp_pos _) he).trans (div_le_div_of_nonneg_right hn (Real.exp_pos _).le))
theorem price426_radial_low {h w l r:ℝ} {m : ℕ} (hl : 64≤l)
    (old : profilePrice 44.44 46.052 30 1 100000000 m h w l r ≤ 0.315) :
    profilePrice 42.6 46.052 30 1 100000000 m h w l r ≤ 0.69 := by
  exact price426_of_radial (by norm_num) (by linarith) (old_radial_factor (L:=8) (Z:=444400)
    (by norm_num) (by norm_num) (by nlinarith only [hl]) (by norm_num) (by norm_num) (by norm_num)) old
theorem price426_radial_high {h w l r:ℝ} {m : ℕ} (hl : 2≤l)
    (old : profilePrice 44.44 46.052 30 100000000 4047962620 m h w l r ≤ 0.315) :
    profilePrice 42.6 46.052 30 100000000 4047962620 m h w l r ≤ 0.69 := by
  exact price426_of_radial (by norm_num) (by linarith) (old_radial_factor (L:=1.4) (Z:=2600000)
    (by norm_num) (by norm_num) (by nlinarith only [hl]) (by norm_num) (by norm_num) (by norm_num)) old
#print axioms price426_radial_low
#print axioms price426_radial_high
end GoldbachEnergy.Profile

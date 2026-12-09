module
public import PairedUnit3Geometry
@[expose] public section
namespace R32S0Four
theorem precise_paired_width {B T:ℕ} (hB : 2≤B) (sq : 631^2*T≤25*(B-2)^2) :
    126.2*Real.sqrt (T:ℝ)+2≤(B:ℝ) := by
  have hs : (631:ℝ)^2*(T:ℝ) ≤ 25*((B:ℝ)-2)^2 := by
    have h : (((631:ℕ)^2*T:ℕ):ℝ) ≤ ((25*(B-2)^2:ℕ):ℝ) := by exact_mod_cast sq
    push_cast [Nat.cast_sub hB] at h
    norm_num at h ⊢
    exact h
  have hb : (2:ℝ)≤(B:ℝ) := by exact_mod_cast hB
  have h : Real.sqrt (T:ℝ) ≤ 5*((B:ℝ)-2)/631 :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [hs]⟩
  linarith only [h]
end R32S0Four

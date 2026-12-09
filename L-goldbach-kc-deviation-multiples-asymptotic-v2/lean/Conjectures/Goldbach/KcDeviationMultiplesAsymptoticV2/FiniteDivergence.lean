import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

noncomputable def finiteKL {ι : Type} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

private theorem kl_atom_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    2 * (p - Real.sqrt p * Real.sqrt q) ≤ p * Real.log (p/q) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' := hs hp'
  have hratio : 0 < q/p := div_pos hq' hp'
  have hr : Real.log (Real.sqrt (q/p)) ≤ Real.sqrt (q/p) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hratio)
  have hlog : 2 * Real.log (Real.sqrt (q/p)) = -Real.log (p/q) := by
    rw [Real.log_sqrt hratio.le, Real.log_div hq'.ne' hp'.ne', Real.log_div hp'.ne' hq'.ne']
    ring
  have hprod : p * Real.sqrt (q/p) = Real.sqrt p * Real.sqrt q := by
    rw [Real.sqrt_div hq]
    have hsp := Real.sqrt_pos.2 hp'
    rw [← mul_div_assoc]
    apply (div_eq_iff hsp.ne').2
    calc
      p * Real.sqrt q = (Real.sqrt p)^2 * Real.sqrt q := by rw [Real.sq_sqrt hp]
      _ = Real.sqrt p * Real.sqrt q * Real.sqrt p := by ring
  have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*p by positivity)
  linarith only [h, congrArg (fun x => p*x) hlog, hprod]

/-- A square-root proof of the factor-four Pinsker variant. The factor four
is enough to give common mass at least one half at the cut 1/16 in Lemma 15. -/
theorem finite_kl_controls_l1 {ι : Type} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i∈s, 0≤p i) (hq : ∀ i∈s, 0≤q i)
    (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1)
    (hs : ∀ i∈s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, |p i - q i|)^2 ≤ 4 * finiteKL s p q := by
  let a i := Real.sqrt (p i)
  let b i := Real.sqrt (q i)
  let e := ∑ i ∈ s, (a i - b i)^2
  let f := ∑ i ∈ s, (a i + b i)^2
  have ha : ∀ i∈s, (a i)^2 = p i := fun i hi => Real.sq_sqrt (hp i hi)
  have hb : ∀ i∈s, (b i)^2 = q i := fun i hi => Real.sq_sqrt (hq i hi)
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hef : e + f = 4 := by
    calc
      _ = ∑ i ∈ s, (2*p i + 2*q i) := by
        dsimp [e,f]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        nlinarith only [ha i hi,hb i hi]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1,hq1]; norm_num
  have hEK : e ≤ finiteKL s p q := by
    have hsum := Finset.sum_le_sum (fun i hi => kl_atom_bound (hp i hi) (hq i hi) (hs i hi))
    unfold finiteKL
    refine le_trans ?_ hsum
    apply le_of_eq
    calc
      e = ∑ i ∈ s, (2*(p i - (a i*b i)) + (q i - p i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        nlinarith only [ha i hi, hb i hi]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1,hq1,sub_self,add_zero]
  have hl : ∀ i∈s, |p i-q i| = |a i-b i| *(a i+b i) := by
    intro i hi
    have hdiff : p i-q i=(a i-b i)*(a i+b i) := by nlinarith only [ha i hi,hb i hi]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |a i-b i|) (fun i => a i+b i)
  simp only [sq_abs] at hCS
  calc
    _ = (∑ i ∈ s, |a i-b i| *(a i+b i))^2 := by congr 1; exact Finset.sum_congr rfl hl
    _ ≤ e*f := hCS
    _ ≤ 4*e := by
      have hf : f≤4 := by linarith only [hef,he]
      calc
        e*f ≤ e*4 := mul_le_mul_of_nonneg_left hf he
        _ = _ := mul_comm _ _
    _ ≤ 4*finiteKL s p q := by linarith only [hEK]

/-- For the two good translates of the same mixture in Lemma 15, the
sum of the common masses is at least one half. -/
theorem finite_kl_common_mass {ι : Type} (s : Finset ι) (p q r : ι → ℝ)
    (hp : ∀ i∈s, 0≤p i) (hq : ∀ i∈s, 0≤q i) (hr : ∀ i∈s, 0≤r i)
    (hp1 : ∑ i ∈ s, p i = 1) (hq1 : ∑ i ∈ s, q i = 1) (hr1 : ∑ i ∈ s, r i = 1)
    (hpr : ∀ i∈s, 0 < p i → 0 < r i) (hqr : ∀ i∈s, 0 < q i → 0 < r i)
    (hkp : finiteKL s p r ≤ 1/16) (hkq : finiteKL s q r ≤ 1/16) :
    (1:ℝ)/2 ≤ ∑ i∈s, min (p i) (q i) := by
  have hsmall (u : ι → ℝ) (hu : ∀ i∈s, 0≤u i) (hu1 : ∑ i∈s, u i=1)
      (hur : ∀ i∈s, 0<u i → 0<r i) (hk : finiteKL s u r ≤ 1/16) :
      ∑ i∈s, |u i-r i| ≤ (1:ℝ)/2 := by
    have h := finite_kl_controls_l1 s u r hu hr hu1 hr1 hur
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [h,hk]
  have hp' := hsmall p hp hp1 hpr hkp
  have hq' := hsmall q hq hq1 hqr hkq
  have habs : (∑ i∈s, |p i-q i|) ≤ 1 := by
    calc
      _ ≤ ∑ i∈s, (|p i-r i|+|q i-r i|) := Finset.sum_le_sum (fun i _ => by
        rw [abs_sub_comm (q i) (r i)]
        exact abs_sub_le (p i) (r i) (q i))
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith only [hp',hq']
  have hm : 2*(∑ i∈s, min (p i) (q i)) = 2-(∑ i∈s, |p i-q i|) := by
    calc
      _ = ∑ i∈s, (p i+q i-|p i-q i|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rcases le_total (p i) (q i) with h|h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hp1,hq1]; norm_num
  linarith only [habs,hm]

end GoldbachWork

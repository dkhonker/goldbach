import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- The mean relative entropy of a mixture's rows is its entropy gain.
The result includes zero rows and zero atoms without undefined divisions. -/
theorem mixture_kl_gain {ι κ : Type} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (q : ι → κ → ℝ) (hw : ∀ i∈s, 0≤w i) (hq : ∀ i∈s, ∀ j∈t, 0≤q i j) :
    let r := fun j => ∑ i∈s, w i * q i j
    (∑ i∈s, w i * ∑ j∈t, q i j * Real.log (q i j / r j)) =
      (∑ j∈t, Real.negMulLog (r j)) -
        ∑ i∈s, w i * ∑ j∈t, Real.negMulLog (q i j) := by
  intro r
  have hterm (i : ι) (hi : i∈s) (j : κ) (hj : j∈t) :
      w i * (q i j * Real.log (q i j / r j)) =
      w i * q i j * (-Real.log (r j)) - w i * Real.negMulLog (q i j) := by
    by_cases hwi : w i=0
    · simp [hwi]
    by_cases hqij : q i j=0
    · simp [hqij]
    have hr : 0 < r j := by
      have hle : w i * q i j ≤ r j :=
        Finset.single_le_sum (fun k hk => mul_nonneg (hw k hk) (hq k hk j hj)) hi
      exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hw i hi) (Ne.symm hwi))
        (lt_of_le_of_ne (hq i hi j hj) (Ne.symm hqij))) hle
    rw [Real.log_div hqij hr.ne', Real.negMulLog]
    ring
  calc
    _ = ∑ i∈s, ∑ j∈t, w i * (q i j * Real.log (q i j / r j)) := by
      simp only [Finset.mul_sum]
    _ = ∑ i∈s, ∑ j∈t, (w i * q i j * (-Real.log (r j)) -
        w i * Real.negMulLog (q i j)) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hterm i hi)
    _ = _ := by
      simp only [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul]
        simp only [r,Real.negMulLog]
        ring
      · simp only [Finset.mul_sum]

/-- Half of a finite probability mass lies below the positive threshold if
the mean of the nonnegative statistic is at most half that threshold. -/
theorem half_mass_sublevel {ι : Type} (s : Finset ι) (p d : ι → ℝ) (c : ℝ)
    (hc : 0<c) (hp : ∀ i∈s, 0≤p i) (hd : ∀ i∈s, 0≤d i)
    (hp1 : ∑ i∈s, p i=1) (hmean : ∑ i∈s, p i*d i ≤ c/2) :
    (1:ℝ)/2 ≤ ∑ i∈s.filter (fun i => d i ≤ c), p i := by
  classical
  have hbad : c * (∑ i∈s.filter (fun i => ¬d i ≤ c), p i) ≤ c/2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i∈s.filter (fun i => ¬d i ≤ c), p i * d i :=
        Finset.sum_le_sum (fun i hi => by
          rw [mul_comm c (p i)]
          exact mul_le_mul_of_nonneg_left
            (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
            (hp i (Finset.mem_filter.mp hi).1))
      _ ≤ ∑ i∈s, p i*d i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i hi _ => mul_nonneg (hp i hi) (hd i hi))
      _ ≤ c/2 := hmean
  have hbad' : (∑ i∈s.filter (fun i => ¬d i ≤ c), p i) ≤ 1/2 := by
    apply (mul_le_mul_iff_of_pos_left hc).mp
    linarith only [hbad]
  have hp' := Finset.sum_filter_add_sum_filter_not s (fun i => d i ≤ c) p
  rw [hp1] at hp'
  linarith only [hp',hbad']

end GoldbachWork

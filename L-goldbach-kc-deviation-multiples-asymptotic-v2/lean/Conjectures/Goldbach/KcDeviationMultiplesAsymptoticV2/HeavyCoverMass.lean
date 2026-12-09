import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GoldbachWork
open scoped BigOperators

/-- The union bound for masses still works when the cover has overlaps.
One member contains at least a proportion 1/R of the original mass. -/
theorem cover_mass_witness {ι α : Type} [DecidableEq α] (F : Finset ι)
    (hne : F.Nonempty) (S : Finset α) (W : ι → Finset α) (f : α → ℝ) (R : ℝ)
    (hR : (F.card:ℝ) ≤ R) (hf : ∀ x, 0≤f x)
    (hcov : ∀ x∈S, ∃ a∈F, x∈W a) :
    ∃ a∈F, (∑ x∈S, f x) ≤ R*(∑ x∈W a, f x) := by
  let mass a := ∑ x∈W a, f x
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image F mass hne
  refine ⟨a,ha,?_⟩
  have hm0 : 0≤mass a := Finset.sum_nonneg (fun x _ => hf x)
  calc
    _ ≤ ∑ x∈S, ∑ b∈F, if x∈W b then f x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨b,hb,hxb⟩ := hcov x hx
      have h := Finset.single_le_sum (f := fun j => if x∈W j then f x else 0)
        (fun j _ => by split_ifs <;> positivity [hf x]) hb
      simpa only [if_pos hxb] using h
    _ = ∑ b∈F, ∑ x∈S.filter (fun x => x∈W b), f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_filter]
    _ ≤ ∑ b∈F, mass b :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => hf x)
    _ ≤ ∑ _b∈F, mass a := Finset.sum_le_sum hmax
    _ = F.card * mass a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hR hm0

/-- Numerical part of (60)–(61), with the three exponential costs kept
separate. This feeds the exact progression incidence argument. -/
theorem concentration_density_bookkeeping
    (b b' q s Pi A cs cq w : ℝ) (hb : 0<b) (hq : 0<q) (hPi : 0<Pi)
    (hlo : Real.exp (-cs) / Pi ≤ s)
    (hhi : s ≤ Real.exp cs / Pi)
    (hQ : q ≤ Real.exp cq * s)
    (hmass : b * (s * (Pi*Real.exp (-w))) / Real.exp cq ≤ b')
    (hsub : b' ≤ q)
    (hprod : Real.exp (-2*A) ≤ b*Pi) :
    b * Real.exp (-(cs+w+cq)) ≤ q ∧
      Real.exp (-(2*A+2*cs+w+2*cq)) ≤ b'/q := by
  have hp : 0 < Real.exp cq := Real.exp_pos _
  have hlower : b * Real.exp (-(cs+w+cq)) ≤ b' := by
    calc
      _ = b * ((Real.exp (-cs)/Pi) * (Pi*Real.exp (-w))) / Real.exp cq := by
        rw [show -(cs+w+cq)=-cs+-w+-cq by ring,
          Real.exp_add, Real.exp_add, Real.exp_neg cq]
        field_simp [hPi.ne',hp.ne']
      _ ≤ b * (s*(Pi*Real.exp (-w))) / Real.exp cq :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlo (by positivity)) hb.le) hp.le
      _ ≤ _ := hmass
  refine ⟨hlower.trans hsub,?_⟩
  have hupper : q ≤ Real.exp (cq+cs)/Pi := by
    rw [Real.exp_add, mul_div_assoc]
    exact hQ.trans (mul_le_mul_of_nonneg_left hhi hp.le)
  have hex0 : 0 < Real.exp (cq+cs) := Real.exp_pos _
  calc
    _ = (Real.exp (-2*A)) * Real.exp (-(cs+w+cq)) / Real.exp (cq+cs) := by
      rw [show -(2*A+2*cs+w+2*cq)=(-2*A)+(-(cs+w+cq))+(-(cq+cs)) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg (cq+cs)]
      ring
    _ ≤ (b*Pi) * Real.exp (-(cs+w+cq)) / Real.exp (cq+cs) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le) hex0.le
    _ = (b*Real.exp (-(cs+w+cq))) / (Real.exp (cq+cs)/Pi) := by
      field_simp [hPi.ne',hex0.ne']
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) hq hupper).trans
      (div_le_div_of_nonneg_right hlower hq.le)

end GoldbachWork

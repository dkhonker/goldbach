import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace GoldbachWork
open scoped BigOperators

noncomputable def finiteEntropy {ι : Type} (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Real.negMulLog (p i)

noncomputable def jointMarginal {ι κ : Type} (t : Finset κ) (p : ι → κ → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ t, p i j

noncomputable def jointConditional {ι κ : Type} (t : Finset κ) (p : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  p i j / jointMarginal t p i

/-- Chain rule for arbitrary finite nonnegative mass tables. Empty and zero
marginals contribute zero to both sides without a normalization convention. -/
theorem finite_entropy_chain {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (p : ι → κ → ℝ) (hp : ∀ i∈s, ∀ j∈t, 0≤p i j) :
    (∑ i ∈ s, ∑ j ∈ t, Real.negMulLog (p i j)) =
      finiteEntropy s (jointMarginal t p) +
      ∑ i ∈ s, jointMarginal t p i * finiteEntropy t (jointConditional t p i) := by
  unfold finiteEntropy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : jointMarginal t p i=0
  · have hr : ∀ j∈t, p i j=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (hp i hi)).mp h0
    simp only [h0, Real.negMulLog_zero, zero_mul, add_zero]
    exact Finset.sum_eq_zero (fun j hj => by rw [hr j hj, Real.negMulLog_zero])
  · have hw (j : κ) : p i j = jointMarginal t p i * jointConditional t p i j := by
      unfold jointConditional
      field_simp
    have hsum : ∑ j ∈ t, jointConditional t p i j = 1 := by
      unfold jointConditional
      rw [← Finset.sum_div]
      exact div_self h0
    calc
      _ = ∑ j ∈ t, (jointConditional t p i j * Real.negMulLog (jointMarginal t p i) +
          jointMarginal t p i * Real.negMulLog (jointConditional t p i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        conv_lhs => rw [hw j]
        exact Real.negMulLog_mul _ _
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]

/-- Concavity for finite Shannon entropy implies the loss of entropy on
conditioning, for any supplied finite conditional laws and row weights. -/
theorem finite_entropy_mixture {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (q : ι → κ → ℝ)
    (hw : ∀ i∈s, 0≤w i) (hs : ∑ i∈s, w i=1)
    (hq : ∀ i∈s, ∀ j∈t, 0≤q i j) :
    (∑ i ∈ s, w i * finiteEntropy t (q i)) ≤
      finiteEntropy t (fun j => ∑ i ∈ s, w i * q i j) := by
  unfold finiteEntropy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  exact Real.concaveOn_negMulLog.le_map_sum hw hs (fun i hi => hq i hi j hj)

/-- Shared algebraic part of the entropy-distance recurrence. The four
entropy-chain outputs supplied here are exactly at the required scale. -/
theorem entropy_distance_step (b₁ prev next cond gPrev gNext lambda : ℝ)
    (hchain : next + cond ≤ b₁ + prev)
    (hminimum : b₁ - (lambda/2)*(gNext-gPrev) ≤ cond) :
    next ≤ prev + (lambda/2)*(gNext-gPrev) := by
  linarith only [hchain,hminimum]

/-- The entropy-distance errors telescope without any loss in the constant. -/
theorem entropy_distance_telescope (b g : ℕ → ℝ) (lambda : ℝ)
    (hstep : ∀ n, b (n+1) ≤ b n + (lambda/2)*(g (n+1)-g n)) :
    ∀ n, b n ≤ b 0 + (lambda/2)*(g n - g 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have h := hstep n
      linarith only [h, ih]


/-- Iteration of the dyadic entropy-growth recurrence.  Here the sequence
index enumerates doubling steps; the lemma does not assert the recurrence. -/
theorem entropy_dyadic_iterations (G : ℕ → ℝ) (A R : ℝ) (hA : 0≤A) (hR : 1≤R)
    (hzero : G 0=0) (hiter : ∀ n, G (n+1) ≤ R*G n + A) :
    ∀ n, G n ≤ A*(n:ℝ)*R^n := by
  intro n
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
      have hR0 : 0≤R := zero_le_one.trans hR
      have hPow : 1≤R^(n+1) := one_le_pow₀ hR
      calc
        _ ≤ R*G n + A := hiter n
        _ ≤ R*(A*(n:ℝ)*R^n) + A := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih hR0) (le_refl A)
        _ ≤ R*(A*(n:ℝ)*R^n) + A*R^(n+1) := by
          have h := mul_le_mul_of_nonneg_left hPow hA
          linarith only [h]
        _ = _ := by rw [pow_succ, Nat.cast_succ]; ring

end GoldbachWork

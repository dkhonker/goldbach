import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
namespace GoldbachWork

/-- The final long-progression argument never needs an analytic estimate
at small N. The published cutoff λ≥2^10 already forces N≥9 solely from
the containment of the progression in the integer window [N,2N]. -/
theorem long_window_forces_N_ge_nine (N : ℕ) (P : Finset ℕ)
    (hspan : ∀ n∈P, N≤n ∧ n≤2*N)
    (hlog : (2:ℝ)^10 ≤ Real.log (P.card:ℝ)) : 9≤N := by
  have hsub : P ⊆ Finset.Icc N (2*N) := fun n hn => Finset.mem_Icc.mpr (hspan n hn)
  have hcard : P.card≤N+1 := by
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  by_contra! hN
  have hn : P.card≤9 := by omega
  have hnonzero : P.card≠0 := by
    intro h0
    rw [h0, Nat.cast_zero,Real.log_zero] at hlog
    norm_num at hlog
  have hpos : (0:ℝ)<P.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnonzero)
  have hcard' : (P.card:ℝ)≤9 := by exact_mod_cast hn
  have hle := Real.log_le_sub_one_of_pos hpos
  norm_num at hlog
  linarith only [hlog,hcard',hle]

end GoldbachWork

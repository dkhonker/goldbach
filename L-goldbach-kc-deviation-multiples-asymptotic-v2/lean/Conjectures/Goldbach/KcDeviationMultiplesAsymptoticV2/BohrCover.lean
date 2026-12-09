import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Positivity
namespace GoldbachWork
open scoped Pointwise

/-- Ruzsa covering step at the end of Lemma 15. A large subset whose
differences lie in Q gives a cover by a bounded number of translates of Q. -/
theorem cover_from_large_subset {G : Type} [DecidableEq G] [AddCommGroup G]
    (A S Q : Finset G) (K : ℝ) (hne : S.Nonempty) (hSA : S⊆A)
    (hAA : ((A+A).card:ℝ) ≤ K*(A.card:ℝ)) (hQ : S-S⊆Q) :
    ∃ F ⊆ A, (F.card:ℝ) ≤ K*(A.card:ℝ)/(S.card:ℝ) ∧ A⊆F+Q := by
  have hs : (0:ℝ)<S.card := by exact_mod_cast hne.card_pos
  have hAS_nat : (A+S).card ≤ (A+A).card :=
    Finset.card_le_card (Finset.add_subset_add (fun _ h => h) hSA)
  have hAS : ((A+S).card:ℝ) ≤ K*(A.card:ℝ) :=
    (by exact_mod_cast hAS_nat : ((A+S).card:ℝ) ≤ ((A+A).card:ℝ)).trans hAA
  have hK : ((A+S).card:ℝ) ≤ (K*(A.card:ℝ)/(S.card:ℝ))*(S.card:ℝ) := by
    rwa [div_mul_cancel₀ _ hs.ne']
  obtain ⟨F,hFA,hF,hcov⟩ := Finset.ruzsa_covering_add hne hK
  exact ⟨F,hFA,hF,hcov.trans (Finset.add_subset_add (fun _ h => h) hQ)⟩

end GoldbachWork

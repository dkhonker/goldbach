module
public import SingleMissing437Shape
public import SingleRemainingInput
public import ProgressivePairedGeometry
@[expose] public section
namespace R32S0Four
theorem four_from_paired_width_and_tail (rh : RiemannHypothesis)
    (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n)
    (B T : ℕ) (hB : 2≤B) (he : Even B) (ht : T≤10^27)
    (sq : 631^2*T≤25*(B-2)^2) (cert : PairedFiniteCut B)
    (tail : ∀ n : ℕ, T≤n → BridgePure.Four n) :
    ∀ n : ℕ, 2≤n → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n := by
  have h := progressive_checked_finite_prefix rh head B T ht he (precise_paired_width hB sq) cert
  intro n h2
  by_cases hn : n≤T
  · exact h n h2 hn
  · exact tail n (by omega)
theorem four_shape_from_prefix_429 (rh : RiemannHypothesis)
    (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n)
    (tail : ∀ n : ℕ, 4277954364803169323≤n → BridgePure.Four n)
    (cert : PairedFiniteCut 261022189700) : ∀ n : ℕ, 2≤n → BridgePure.Four n :=
  four_from_paired_width_and_tail rh head 261022189700 4277954364803169323 (by decide) (by decide) (by decide) (by decide) cert tail
#print axioms four_shape_from_prefix_429
end R32S0Four

module
public import SingleMissing429Shape
@[expose] public section
namespace R32S0Four
theorem frozen_geometry_426 (rh : RiemannHypothesis)
    (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n)
    (tail : ∀ n : ℕ, 3169173924735215241≤n → BridgePure.Four n)
    (cert : PairedFiniteCut 224663433524) : ∀ n : ℕ, 2≤n → BridgePure.Four n :=
  four_from_paired_width_and_tail rh head 224663433524 3169173924735215241 (by decide) (by decide) (by decide) (by decide) cert tail
#print axioms frozen_geometry_426
end R32S0Four

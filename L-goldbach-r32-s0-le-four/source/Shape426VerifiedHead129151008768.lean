module
public import SingleMissing429Shape
@[expose] public section
namespace R32S0Four
theorem range_from_426_cut_129151008768 (rh : RiemannHypothesis)
    (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n)
    (cert : PairedFiniteCut 129151008768) : ∀ n : ℕ, 2≤n → n≤1047313967545503505 → BridgePure.Four n :=
  progressive_checked_finite_prefix rh head 129151008768 1047313967545503505 (by decide) (by decide)
    (precise_paired_width (by decide) (by decide)) cert
end R32S0Four

import Main
import Unit426Glue
import UnitThreeFourGlue
import Shorter426FiniteShape
import BoundedHeadPublicShape
import Seal426CheckedCut129151008768
import Shape426VerifiedHead129151008768
namespace R32S0Four
theorem odd_not_divisible_by_three_from_exp426 :
    ∀ n : ℕ, 3169173924735215236≤n → Odd n → ¬3∣n → Three n :=
  unit426_odd_explicit riemannHypothesis LFunction_eq_zero_re_of_isPrimitive
theorem four_from_exp426_by_unit_three :
    ∀ n : ℕ, 3169173924735215241≤n → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n :=
  four_of_tail_unit3 (B:=3169173924735215236) odd_not_divisible_by_three_from_exp426
theorem frozen_if_paired_prefix_224663433524 (cert : PairedFiniteCut 224663433524) :
    ∀ n : ℕ, 2≤n → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n :=
  frozen_geometry_426 riemannHypothesis head_for_single_remaining_certificate four_from_exp426_by_unit_three cert
theorem official426_head_through_1047313967545503505 :
    ∀ n : ℕ, 2≤n → n≤1047313967545503505 → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n :=
  range_from_426_cut_129151008768 riemannHypothesis head_for_single_remaining_certificate checked_cut_for_426_129151008768
end R32S0Four

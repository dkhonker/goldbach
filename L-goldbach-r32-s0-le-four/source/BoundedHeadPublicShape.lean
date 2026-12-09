import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Narrow16Final
namespace R32S0Four
theorem head_for_single_remaining_certificate :
    ∀ n : ℕ, 2≤n → n≤1225000000000000 →
    ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n :=
  Narrow16.literal_four_through_1225000000000000
end R32S0Four

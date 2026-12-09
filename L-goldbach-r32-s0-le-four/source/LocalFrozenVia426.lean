import Deep426Official
import Complete426FiniteCut226039431168
namespace R32S0Four
theorem local_frozen_r32_s0_le_four_via426 : by
    classical
    exact ∀ n : ℕ, 2 ≤ n →
      ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n :=
  frozen_if_paired_prefix_224663433524 certified_cut_for_deep426
end R32S0Four

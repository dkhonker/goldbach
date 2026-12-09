module
public import NatOnlyPairedFoldSeal
@[expose] public section
namespace R32S0Four
/-- An isolated failure is allowed: either the even number or the preceding
even number must be binary. This is the only premise of the official root. -/
def PairedFiniteCut (B : ℕ) : Prop :=
  ∀ m : ℕ, Even m → 4≤m → m≤B →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m-2)
end R32S0Four

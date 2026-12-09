import AdjacentOdd
import FiniteLadder

namespace R32S0Four

def BinaryOrPrevious (B : ℕ) : Prop :=
  ∀ m, Even m → 4 ≤ m → m ≤ B → Two m ∨ Two (m-2)

/-- Any source of a prime in a short interval can supply this exact format;
a certified ladder and an explicit prime-gap result are two possible providers. -/
def OddPrimeWindow (H B : ℕ) : Prop :=
  ∀ n, Odd n → 7 ≤ n → n < H →
    ∃ p, p.Prime ∧ Odd p ∧ p+4 ≤ n ∧ n-p ≤ B

private theorem pickThree {p m : ℕ} (hp : p.Prime) (h : Two m) : Three (p+m) := by
  obtain ⟨q,r,hq,hr,hs⟩ := h
  exact ⟨p,q,r,hp,hq,hr,by omega⟩

/-- Unlike binary Goldbach up to B, this finite hypothesis allows arbitrary isolated
failed even values. A single odd prime shift preserves the neighboring alternative. -/
theorem paired_interval_from_window {H B : ℕ} (hB : BinaryOrPrevious B)
    (win : OddPrimeWindow H B) :
    ∀ n, Odd n → 7 ≤ n → n < H → (Three n ∨ Three (n-2)) := by
  intro n ho h7 hh
  obtain ⟨p,hp,hpo,hle,hub⟩ := win n ho h7 hh
  have he : Even (n-p) := by
    obtain ⟨k,hk⟩ := ho; obtain ⟨j,hj⟩ := hpo
    exact ⟨k-j,by omega⟩
  rcases hB (n-p) he (by omega) hub with h | h
  · left; have t := pickThree hp h
    rwa [show p+(n-p)=n by omega] at t
  · right; have t := pickThree hp h
    rwa [show p+(n-p-2)=n-2 by omega] at t

/-- A platform-porting target: pairwise binary coverage and a prime window below
the analytic threshold are sufficient. This theorem assumes, and does not claim to
supply, the finite large-scale certificates or the uniform analytic estimate. -/
theorem frozen_from_paired_finite_and_tail {H B : ℕ} (hB : BinaryOrPrevious B)
    (win : OddPrimeWindow H B)
    (tail : ∀ n, Odd n → H ≤ n → Three n) : ∀ n, 2 ≤ n → Four n := by
  apply adjacent_implies_frozen
  intro n h7 ho
  apply Or.inr; apply Or.inr
  by_cases hH : n < H
  · exact paired_interval_from_window hB win n ho h7 hH
  · exact Or.inl (tail n ho (by omega))

#print axioms frozen_from_paired_finite_and_tail
end R32S0Four

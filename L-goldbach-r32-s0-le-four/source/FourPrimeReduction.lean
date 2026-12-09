import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Reduction and finite-range assembly, not an unconditional proof of the platform task. -/
namespace R32S0Four

def Four (n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n

def Three (n : ℕ) : Prop := ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem tiny (n : ℕ) (h2 : 2 ≤ n) (h10 : n < 10) : Four n := by
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[2], by decide⟩
  · exact ⟨[3], by decide⟩
  · exact ⟨[2,2], by decide⟩
  · exact ⟨[5], by decide⟩
  · exact ⟨[3,3], by decide⟩
  · exact ⟨[7], by decide⟩
  · exact ⟨[3,5], by decide⟩
  · exact ⟨[3,3,3], by decide⟩

theorem from_three {n : ℕ} (ht : Three n) : Four n := by
  obtain ⟨p,q,r,hp,hq,hr,hs⟩ := ht
  refine ⟨[p,q,r], by simp, ?_, ?_⟩
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals exact Or.inr (by assumption)
  · simpa [List.sum_cons, Nat.add_assoc] using hs

theorem add_prime_to_three {m p : ℕ} (hp : p.Prime) (ht : Three m) : Four (p + m) := by
  obtain ⟨q,r,s,hq,hr,hs,h⟩ := ht
  refine ⟨[p,q,r,s], by simp, ?_, ?_⟩
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals exact Or.inr (by assumption)
  · simpa [List.sum_cons, Nat.add_assoc] using congrArg (p + ·) h

/-- Use the true odd input n - 3 for even n. The upper cutoff can be any natural. -/
theorem bounded_of_odd {U : ℕ} (ht : ∀ n, 7 ≤ n → n ≤ U → Odd n → Three n)
    (n : ℕ) (h2 : 2 ≤ n) (hu : n ≤ U) : Four n := by
  by_cases h10 : n < 10
  · exact tiny n h2 h10
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k,hk⟩ := he
    have ho' : Odd (n - 3) := ⟨k - 2, by omega⟩
    have h := add_prime_to_three Nat.prime_three (ht (n - 3) (by omega) (by omega) ho')
    rwa [show 3 + (n - 3) = n by omega] at h
  · exact from_three (ht n (by omega) hu ho)

/-- Full frozen conclusion, explicitly conditional on the ternary theorem. -/
theorem frozen_of_ternary (ht : ∀ n, 7 ≤ n → Odd n → Three n) :
    (by
      classical
      exact ∀ n : ℕ, 2 ≤ n →
        ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n) := by
  intro n hn
  exact bounded_of_odd (U := n) (fun m hm _ ho => ht m hm ho) n hn le_rfl

/-- A single missing odd interval is enough. An unbounded existential threshold does not,
by itself, prove that the gap is empty. -/
theorem frozen_of_cutoff {C : ℕ}
    (lo : ∀ n, 7 ≤ n → n < C → Odd n → Three n)
    (hi : ∀ n, C ≤ n → Odd n → Three n) : ∀ n, 2 ≤ n → Four n := by
  apply frozen_of_ternary
  intro n h7 ho
  rcases lt_or_ge n C with h | h
  · exact lo n h7 h ho
  · exact hi n h ho

#print axioms frozen_of_ternary
end R32S0Four

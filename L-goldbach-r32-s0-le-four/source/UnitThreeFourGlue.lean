import FourPrimeReduction
namespace R32S0Four
/-- Only the coprime-to-three inputs need a sharper analytic certificate. -/
theorem four_of_tail_unit3 {B : ℕ}
    (ht : ∀ m, B≤m → Odd m → ¬3∣m → Three m) :
    ∀ n, B+5≤n → Four n := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · by_cases h : 3∣n-3
    · have hh : ¬3∣n-5 := by omega
      have ht' := ht (n-5) (by omega) ⟨k-3,by omega⟩ hh
      simpa only [show 5+(n-5)=n by omega] using add_prime_to_three (by decide : Nat.Prime 5) ht'
    · have ht' := ht (n-3) (by omega) ⟨k-2,by omega⟩ h
      simpa only [show 3+(n-3)=n by omega] using add_prime_to_three Nat.prime_three ht'
  · by_cases h : 3∣n
    · have hh : ¬3∣n-2 := by omega
      have ht' := ht (n-2) (by omega) ⟨k-1,by omega⟩ hh
      simpa only [show 2+(n-2)=n by omega] using add_prime_to_three Nat.prime_two ht'
    · exact from_three (ht n (by omega) ⟨k,hk⟩ h)
#print axioms four_of_tail_unit3
end R32S0Four

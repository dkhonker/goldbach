import PostStripPrimeLadder
import DenseTo4BJoin
namespace R32S0Four
theorem single_window_step {B L p : ℕ} (hp:p.Prime) (ho:Odd p) (h:p+4≤L+1)
    (old : WindowThrough B L) : WindowThrough B (p+B) := by
  intro n hn h7 htop
  by_cases hl:n≤L
  · exact old n hn h7 hl
  · exact ⟨p,hp,ho,by omega,by omega⟩
theorem four_of_narrow_window {E : ℕ} (hw : WindowThrough 4294967296 E) :
    ∀ n : ℕ, 2≤n → n≤E → Four n := by
  have hwindow : OddPrimeWindow (E+1) 4294967296 := by
    intro n ho h7 hE
    exact hw n ho h7 (by omega)
  have h:=paired_interval_from_window Dense.paired_to_4294967296 hwindow
  intro n h2 hE
  by_cases ht:n<10
  · exact tiny n h2 ht
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩:=he
    have hodd : Odd (n-3) := ⟨k-2,by omega⟩
    rcases h (n-3) hodd (by omega) (by omega) with hh|hh
    · have v:=add_prime_to_three Nat.prime_three hh
      rwa [show 3+(n-3)=n by omega] at v
    · have v:=add_prime_to_three (by decide : Nat.Prime 5) hh
      rwa [show 5+(n-3-2)=n by omega] at v
  · rcases h n ho (by omega) (by omega) with hh|hh
    · exact from_three hh
    · have v:=add_prime_to_three Nat.prime_two hh
      rwa [show 2+(n-2)=n by omega] at v
#print axioms four_of_narrow_window
end R32S0Four

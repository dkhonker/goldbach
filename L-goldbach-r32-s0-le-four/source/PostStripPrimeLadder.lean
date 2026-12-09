import PairedFiniteBridge
import GridAnchorCheck

namespace R32S0Four

def WindowThrough (B E : ℕ) : Prop :=
  ∀ n, Odd n → 7 ≤ n → n ≤ E →
    ∃ p, p.Prime ∧ Odd p ∧ p+4 ≤ n ∧ n-p ≤ B

theorem window_small (B : ℕ) : WindowThrough B (B+3) := by
  intro n _ h7 htop
  exact ⟨3,Nat.prime_three,⟨1,rfl⟩,by omega,by omega⟩

def gridWindowCheck (e B E : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], L => decide (E ≤ L)
  | (k,a) :: rows, L =>
    anchorCheck e k a &&
      (decide (anchorN e k % 2=1 ∧ anchorN e k+4≤L+1) &&
       gridWindowCheck e B E rows (anchorN e k+B))

theorem gridWindow_sound {e B E : ℕ} (rows : List (ℕ × ℕ)) (L : ℕ)
    (prev : WindowThrough B L) (ok : gridWindowCheck e B E rows L = true) : WindowThrough B E := by
  induction rows generalizing L with
  | nil =>
    have hle : E≤L := of_decide_eq_true ok
    intro n ho h7 he
    exact prev n ho h7 (he.trans hle)
  | cons x xs ih =>
    obtain ⟨k,a⟩ := x
    simp only [gridWindowCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hc,⟨hod,hmeet⟩,hmore⟩ := ok
    apply ih (anchorN e k+B) _ hmore
    intro n ho h7 htop
    by_cases hprev : n≤L
    · exact prev n ho h7 hprev
    · exact ⟨anchorN e k,anchorCheck_sound hc,⟨anchorN e k/2,by omega⟩,by omega,by omega⟩

#print axioms gridWindow_sound
end R32S0Four

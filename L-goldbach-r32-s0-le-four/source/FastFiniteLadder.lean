import FiniteLadder
namespace R32S0Four

/-- Structural kernel computation: test only trial divisors up to sqrt n.
Mathlib's default kernel Decidable instance for Prime instead tries all m < n. -/
def primeTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all
    (fun d => decide (d < 2 ∨ n % d ≠ 0))

theorem primeTrial_sound {n : ℕ} (h : primeTrial n = true) : n.Prime := by
  simp only [primeTrial, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro m h2 hs hdiv
  have hm := List.all_eq_true.mp h.2 m (List.mem_range.mpr (by omega))
  exact ((of_decide_eq_true hm).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

def fastRows : List ℕ → ℕ → Bool
  | [], _ => true
  | p::ps, n => (primeTrial p && primeTrial (n-p) && decide (p ≤ n)) && fastRows ps (n+2)

theorem slow_from_fast_rows {ps : List ℕ} {n : ℕ} (h : fastRows ps n = true) :
    rowCheck ps n = true := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    simp only [fastRows, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨primeTrial_sound h.1.1.1, primeTrial_sound h.1.1.2, h.1.2⟩, ih h.2⟩

def fastLadder (B E : ℕ) : List ℕ → ℕ → Bool
  | [], L => decide (E ≤ L)
  | p :: ps, L =>
    (primeTrial p && decide (p % 2 = 1 ∧ p + 4 ≤ L + 1)) && fastLadder B E ps (p+B)

theorem slow_from_fast_ladder {B E : ℕ} {ps : List ℕ} {L : ℕ}
    (h : fastLadder B E ps L = true) : ladderCheck B E ps L = true := by
  induction ps generalizing L with
  | nil => exact h
  | cons p ps ih =>
    simp only [fastLadder, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ladderCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨primeTrial_sound h.1.1,h.1.2⟩,ih h.2⟩

end R32S0Four

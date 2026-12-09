import FourPrimeReduction

/-! All certificate payloads are data. Neither the row generator nor a native evaluator
is trusted. The concrete instances are proved by kernel reduction. -/
namespace R32S0Four

def Two (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def rowCheck : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, n =>
    decide (p.Prime ∧ (n - p).Prime ∧ p ≤ n) && rowCheck ps (n + 2)

theorem rowCheck_sound (ps : List ℕ) (n i : ℕ) (hc : rowCheck ps n = true)
    (hi : i < ps.length) : Two (n + 2*i) := by
  induction ps generalizing n i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.length_cons] at hi
    rcases hc with ⟨⟨hp, hq, hle⟩,ht⟩
    cases i with
    | zero => exact ⟨p,n-p,hp,hq, by omega⟩
    | succ j =>
      have h := ih (n+2) j ht (by omega)
      rwa [show n + 2 * (j + 1) = (n + 2) + 2*j by omega]

theorem binary_interval_of_rows {B : ℕ} (rows : List ℕ)
    (hc : rowCheck rows 4 = true) (hl : B ≤ 2*rows.length + 2) :
    ∀ n, 4 ≤ n → n ≤ B → Even n → Two n := by
  intro n h4 hb he
  obtain ⟨k,hk⟩ := he
  have ht := rowCheck_sound rows 4 (k - 2) hc (by omega)
  rwa [show n = 4 + 2 * (k - 2) by omega]

def ladderCheck (B E : ℕ) : List ℕ → ℕ → Bool
  | [], L => decide (E ≤ L)
  | p :: ps, L =>
    decide (p.Prime ∧ p % 2 = 1 ∧ p + 4 ≤ L + 1) && ladderCheck B E ps (p+B)

/-- Each prime translates the certified even binary interval. The boolean check rules
out gaps between successive translated intervals; no primality oracle is assumed. -/
theorem ladderCheck_sound {B E : ℕ} (binary : ∀ n, 4 ≤ n → n ≤ B → Even n → Two n)
    (ps : List ℕ) (L : ℕ) (hL : ∀ n, 7 ≤ n → n ≤ L → Odd n → Three n)
    (hc : ladderCheck B E ps L = true) : ∀ n, 7 ≤ n → n ≤ E → Odd n → Three n := by
  induction ps generalizing L with
  | nil =>
    simp only [ladderCheck, decide_eq_true_eq] at hc
    intro n h7 he ho
    exact hL n h7 (by omega) ho
  | cons p ps ih =>
    simp only [ladderCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hp, hpo, hs⟩, htail⟩
    apply ih (p+B) ?_ htail
    intro n h7 hpb ho
    by_cases hprev : n ≤ L
    · exact hL n h7 hprev ho
    obtain ⟨k,hk⟩ := ho
    have he : Even (n-p) := ⟨(n-p)/2, by omega⟩
    obtain ⟨q,r,hq,hr,hqr⟩ := binary (n-p) (by omega) (by omega) he
    exact ⟨p,q,r,hp,hq,hr,by omega⟩

theorem finite_four {B E : ℕ} (rows primes : List ℕ)
    (hc : rowCheck rows 4 = true) (hl : B ≤ 2*rows.length + 2)
    (hp : ladderCheck B E primes 6 = true) :
    ∀ n, 2 ≤ n → n ≤ E → Four n := by
  have hb := binary_interval_of_rows rows hc hl
  have ht := ladderCheck_sound hb primes 6 (by intro n h7 h6; omega) hp
  intro n h2 he
  exact bounded_of_odd ht n h2 he

end R32S0Four

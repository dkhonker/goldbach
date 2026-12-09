import PairedDenseRadical
namespace R32S0Four.Dense
/-- Balanced product of exactly 2^k consecutive possible trial divisors; each
arithmetic check uses a bounded modulus instead of reducing modulo all of B!. -/
def spanProduct : ℕ → ℕ → ℕ
  | 0,a => a
  | k+1,a => spanProduct k a * spanProduct k (a+2^k)
def PrimeFactorsIn (V a n : ℕ) : Prop := ∀ p, p.Prime → a≤p → p<a+n → p∣V
theorem spanProduct_dvd {p : ℕ} (k a : ℕ) (h1:a≤p) (h2:p<a+2^k) :
    p∣spanProduct k a := by
  induction k generalizing a with
  | zero => have h : p=a := by simp at h2; omega
            subst p; exact dvd_refl _
  | succ k ih =>
    simp only [spanProduct]
    rw [pow_succ] at h2
    by_cases h:p<a+2^k
    · exact dvd_mul_of_dvd_left (ih a h1 h) _
    · exact dvd_mul_of_dvd_right (ih (a+2^k) (by omega) (by omega)) _
theorem factorsOfPower {V e a k : ℕ} (h : Nat.powMod V e (spanProduct k a)=0) :
    PrimeFactorsIn V a (2^k) := by
  rw [Nat.powMod_def] at h
  intro p hp hl hu
  exact hp.dvd_of_dvd_pow ((spanProduct_dvd k a hl hu).trans (Nat.dvd_of_mod_eq_zero h))
theorem joinFactors {V a l r : ℕ} (hl : PrimeFactorsIn V a l)
    (hr : PrimeFactorsIn V (a+l) r) : PrimeFactorsIn V a (l+r) := by
  intro p hp ha hu
  by_cases h:p<a+l
  · exact hl p hp ha h
  · exact hr p hp (by omega) (by omega)
end R32S0Four.Dense

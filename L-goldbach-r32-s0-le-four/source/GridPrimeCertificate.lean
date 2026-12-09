import Mathlib.NumberTheory.LucasPrimality

/-! A shared radix-2 anchor can be certified with a single modular power test, without
factoring p-1 or trial-dividing each large prime. This is the power-of-two order
argument behind Proth certificates, specialized to a sufficient (strict) square bound. -/
namespace R32S0Four

theorem prime_of_grid_root {n e : ℕ} (h2 : 2 ≤ n) (ho : Odd n)
    (hs : n < (2^(e+1))^2) (a : ZMod n)
    (ha : a^(2^e) = -1) : n.Prime := by
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpgt : 2 < p := by
    by_contra! hn
    have hp2 := hp.two_le
    have hp' : p = 2 := by omega
    have hd' : 2 ∣ n := hp' ▸ hd
    obtain ⟨j,hj⟩ := hd'; obtain ⟨k,hk⟩ := ho
    omega
  haveI : NeZero p := ⟨by omega⟩
  let f := ZMod.castHom hd (ZMod p)
  let b : ZMod p := f a
  have hhalf : b^(2^e) = -1 := by
    change (f a)^(2^e) = -1
    simpa only [map_pow,map_neg,map_one] using congrArg f ha
  have hfull : b^(2^(e+1)) = 1 := by
    rw [pow_succ,pow_mul,hhalf]; simp
  have horder : orderOf b = 2^(e+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime hfull
    intro q hq hdiv
    have hq2 : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),hhalf]
    exact fun h => (ZMod.neg_one_eq_one_iff.mp h).elim (by omega) (by omega)
  have hD : 2^(e+1) ≤ p := by
    calc
      2^(e+1) = orderOf b := horder.symm
      _ ≤ Fintype.card (ZMod p) := orderOf_le_card_univ
      _ = p := ZMod.card p
  have hmin : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hsq := Nat.pow_le_pow_left hD 2
  omega

#print axioms prime_of_grid_root
end R32S0Four

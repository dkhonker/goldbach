import GridPrimeCertificate
namespace R32S0Four

def anchorN (e k : ℕ) : ℕ := 1 + 2^(e+1)*k

/-- A compact tagged witness for any prime on a shared binary-radix grid. No list of
prime factors is included. -/
def anchorCheck (e k a : ℕ) : Bool :=
  let n := anchorN e k
  decide (2 ≤ n ∧ n < (2^(e+1))^2 ∧ n % 2 = 1) &&
    (Nat.powMod a (k * 2^e) n == n-1)

theorem anchorCheck_sound {e k a : ℕ} (h : anchorCheck e k a = true) :
    (anchorN e k).Prime := by
  let n := anchorN e k
  change (decide (2 ≤ n ∧ n < (2^(e+1))^2 ∧ n%2=1) &&
    (Nat.powMod a (k * 2^e) n == n-1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨h2,hbound,hodd⟩,hr⟩ := h
  apply prime_of_grid_root h2 (show Odd n from ⟨n/2,by omega⟩) hbound ((a:ZMod n)^k)
  rw [←pow_mul, ←Nat.cast_pow, ←ZMod.natCast_mod, ←Nat.powMod_def, hr,
    Nat.cast_sub (by omega : 1≤n), ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- Near the upper endpoint used in the external finite argument. This tests a single
anchor only; all-range coverage would also require independent checked bit masks. -/
theorem upper_anchor_564369817601 : Nat.Prime 564369817601 :=
  anchorCheck_sound (e:=19) (k:=538225) (a:=3) (by decide +kernel)

#print axioms upper_anchor_564369817601
end R32S0Four

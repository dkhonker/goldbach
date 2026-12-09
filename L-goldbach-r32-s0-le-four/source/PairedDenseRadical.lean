import PairedDenseKernel
import Mathlib.Data.Nat.Factorial.Basic
namespace R32S0Four.Dense

/-- A supplied prime radical does not need to be trusted: one modular
exponentiation proves that every potential small prime factor divides it. -/
theorem bank_of_radical_power {B V e : ℕ}
    (h : Nat.powMod V e (Nat.factorialBinarySplitting B)=0) : BankSound B V := by
  rw [Nat.powMod_def,←Nat.factorial_eq_factorialBinarySplitting] at h
  intro p hp hle
  exact hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos hle).trans (Nat.dvd_of_mod_eq_zero h))

def anchorProduct (A first : ℕ) : List ℕ → ℕ
  | [] => 1
  | s::ss => (A-(first+2*s))*anchorProduct A first ss

theorem anchor_dvd_product (A first s : ℕ) (ss : List ℕ) (hm : s∈ss) :
    (A-(first+2*s))∣anchorProduct A first ss := by
  induction ss with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with h|h
    · subst x; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

def batchCheck (V first A : ℕ) (ss : List ℕ) : Bool :=
  (Nat.gcd (anchorProduct A first ss) V==1) &&
    ss.all (fun s => decide (first+2*s+2≤A))

theorem batchCheck_sound {B V first A : ℕ} {ss : List ℕ} (hv : BankSound B V)
    (ht : A<(B+1)^2) (hc : batchCheck V first A ss=true) (s : ℕ) (hs : s∈ss) :
    (A-(first+2*s)).Prime ∧ first+2*s≤A := by
  simp only [batchCheck,Bool.and_eq_true,beq_iff_eq] at hc
  have hs' := of_decide_eq_true (List.all_eq_true.mp hc.2 s hs)
  have hcop : Nat.Coprime (anchorProduct A first ss) V := hc.1
  exact ⟨prime_of_bank hv (by omega) (by omega)
    (hcop.coprime_dvd_left (anchor_dvd_product A first s ss hs)),by omega⟩
#print axioms bank_of_radical_power
#print axioms batchCheck_sound
end R32S0Four.Dense

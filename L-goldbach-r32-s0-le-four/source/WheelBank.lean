import Mathlib.Data.Nat.Prime.Basic
namespace R32S0Four

/-- An interval product contains every number in the interval coprime to the wheel. -/
def WheelRange (W lo len V : ℕ) : Prop :=
  ∀ p, lo ≤ p → p < lo+len → Nat.Coprime p W → p ∣ V

def wheelChunk (W lo : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (if Nat.gcd (lo+n) W = 1 then lo+n else 1) * wheelChunk W lo n

theorem wheelChunk_sound (W lo len : ℕ) : WheelRange W lo len (wheelChunk W lo len) := by
  induction len with
  | zero => intro p h1 h2; omega
  | succ n ih =>
    intro p h1 h2 hc
    simp only [wheelChunk]
    by_cases he : p=lo+n
    · subst p
      rw [if_pos hc]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih p h1 (by omega) hc) _

theorem join_wheel {W lo wl wr L R : ℕ} (hl : WheelRange W lo wl L)
    (hr : WheelRange W (lo+wl) wr R) : WheelRange W lo (wl+wr) (L*R) := by
  intro p h1 h2 hc
  by_cases h : p<lo+wl
  · exact dvd_mul_of_dvd_left (hl p h1 h hc) _
  · exact dvd_mul_of_dvd_right (hr p (by omega) (by omega) hc) _

def BankSound (B V : ℕ) : Prop := ∀ p, p.Prime → p≤B → p∣V

theorem bank_of_wheel {W B V : ℕ} (h : WheelRange W 0 (B+1) V) : BankSound B (W*V) := by
  intro p hp hle
  by_cases hm : p∣W
  · exact dvd_mul_of_dvd_left hm _
  · exact dvd_mul_of_dvd_right (h p (by omega) (by omega) (hp.coprime_iff_not_dvd.mpr hm)) _

theorem prime_of_bank {B V n : ℕ} (hv : BankSound B V) (hn : 2≤n)
    (hs : n<(B+1)^2) (hc : Nat.Coprime n V) : n.Prime := by
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hm : p^2≤n := Nat.minFac_sq_le_self (by omega) hcomp
  have hle : p≤B := by
    by_contra! h
    have := Nat.pow_le_pow_left (show B+1≤p by omega) 2
    omega
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.minFac_dvd _,hv p hp hle⟩ hc

/-- Over-rejecting small primes is harmless. A true test is a proven prime. -/
def bankTest (B V n : ℕ) : Bool := decide (2≤n ∧ n<(B+1)^2) && (Nat.gcd n V == 1)

theorem bankTest_sound {B V n : ℕ} (hv : BankSound B V) (h : bankTest B V n=true) :
    n.Prime := by
  simp only [bankTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact prime_of_bank hv h.1.1 h.1.2 h.2

def screenedShifts (B V r D : ℕ) (J : List ℕ) : List ℕ :=
  J.filter (fun j => bankTest B V (r+D*j))

theorem screenedShifts_sound {B V r D : ℕ} {J : List ℕ} (hv : BankSound B V)
    (j : ℕ) (hj : j ∈ screenedShifts B V r D J) : (r+D*j).Prime :=
  bankTest_sound hv (List.mem_filter.mp hj).2

#print axioms bankTest_sound
end R32S0Four

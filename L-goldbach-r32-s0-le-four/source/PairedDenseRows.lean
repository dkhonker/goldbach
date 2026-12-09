import PairedDenseRadical
namespace R32S0Four.Dense

/-- Fixed-radix encoding keeps the certificate to two small terms per block rather
than duplicating a proof term per prime or a bitmap per target. -/
def unpack (rad : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, code => (code%rad) :: unpack rad k (code/rad)

abbrev Row := ℕ × ℕ
def checks (B V bits W : ℕ) : List Row → ℕ → Bool
  | [], _ => true
  | (k,code)::rest,A =>
    let ss:=unpack W k code
    (decide (A<(B+1)^2) && batchCheck V 3 A ss) &&
      (decide (rightShifts (bits ||| (bits <<< 1)) ss &&& (2^W-1) = 2^W-1) &&
        checks B V bits W rest (A+2*W))

theorem checks_sound {B V bits W A : ℕ} (rs : List Row) (hs : Source 3 bits)
    (hv : BankSound B V) (he : Even A) (h4 : 2≤A) (pre : BinaryOrPrevious (A-2))
    (hc : checks B V bits W rs A=true) : BinaryOrPrevious (A + 2*W*rs.length-2) := by
  induction rs generalizing A with
  | nil => simpa using pre
  | cons row rest ih =>
    obtain ⟨k,code⟩:=row
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
    have h:=block_sound (first:=3) (A:=A) (W:=W) (unpack W k code) hs
      (batchCheck_sound hv hc.1.1 hc.1.2) hc.2.1
    have newpre:=extend he pre h
    have even' : Even (A+2*W) := by
      obtain ⟨u,hu⟩:=he;exact ⟨u+W,by omega⟩
    have done':=ih (A:=A+2*W) even' (by omega) newpre hc.2.2
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using done'

#print axioms checks_sound
end R32S0Four.Dense

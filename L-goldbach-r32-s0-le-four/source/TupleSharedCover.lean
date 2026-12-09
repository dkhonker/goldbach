import PairedDenseRows
namespace R32S0Four.Dense
/-- A common list of shifts can pay for the expensive low-prime bitmap only
once, even when its corresponding high anchors differ in each packet lane. -/
theorem common_shift_packet {B V bits W A d K : ℕ} (ss : List ℕ)
    (base : Source 3 bits) (bank : BankSound B V)
    (cover : rightShifts (bits ||| (bits <<< 1)) ss &&& (2^W-1) = 2^W-1)
    (high : ∀ j : Fin K, (decide (A+2*W*d*j.val<(B+1)^2) &&
        batchCheck V 3 (A+2*W*d*j.val) ss) = true) (j : Fin K) :
    ∀ i<W, Two ((A+2*W*d*j.val)+2*i) ∨ Two ((A+2*W*d*j.val)+2*i-2) := by
  have hj:=Bool.and_eq_true_iff.mp (high j)
  exact block_sound (A:=A+2*W*d*j.val) (W:=W) ss base
    (batchCheck_sound bank (of_decide_eq_true hj.1) hj.2) cover
#print axioms common_shift_packet
end R32S0Four.Dense

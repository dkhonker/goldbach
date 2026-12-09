import PairedFiniteBridge
import WheelBank
import Mathlib.Data.Nat.Bitwise

namespace R32S0Four.Dense
def Source (a bits : ℕ) : Prop := ∀ i, bits.testBit i=true → (a+2*i).Prime

def rightShifts (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | s::ss => (bits >>> s) ||| rightShifts bits ss

theorem rightShifts_sound (bits : ℕ) (ss : List ℕ) {i : ℕ}
    (h : (rightShifts bits ss).testBit i=true) : ∃ s∈ss, bits.testBit (s+i)=true := by
  induction ss with
  | nil => simp [rightShifts] at h
  | cons s ss ih =>
    simp only [rightShifts,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨s,List.mem_cons_self,by simpa only [Nat.testBit_shiftRight] using h⟩
    · obtain ⟨u,hu,hb⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ hu,hb⟩

/-- Each marked source prime q can serve at the present even or two units back.
No binary statement is implicitly assumed by either finite boolean check. -/
theorem block_sound {first bits A W : ℕ} (ss : List ℕ)
    (hsmall : Source first bits)
    (hlarge : ∀ s∈ss, (A-(first+2*s)).Prime ∧ first+2*s≤A)
    (hcover : rightShifts (bits ||| (bits <<< 1)) ss &&& (2^W-1) = 2^W-1) :
    ∀ i<W, Two (A+2*i) ∨ Two (A+2*i-2) := by
  intro i hi
  have h := congrArg (fun z : ℕ => z.testBit i) hcover
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
  simp only [hi,decide_true,Bool.and_true] at h
  obtain ⟨s,hs,hb⟩ := rightShifts_sound _ ss h
  obtain ⟨hp,hbound⟩ := hlarge s hs
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  rcases hb with hb|⟨hpos,hb⟩
  · left
    exact ⟨A-(first+2*s),first+2*(s+i),hp,hsmall _ hb,by omega⟩
  · right
    exact ⟨A-(first+2*s),first+2*(s+i-1),hp,hsmall _ hb,by omega⟩

def largeCheck (B V first A : ℕ) (ss : List ℕ) : Bool :=
  ss.all (fun s => decide (first+2*s ≤ A) && bankTest B V (A-(first+2*s)))

theorem largeCheck_sound {B V first A : ℕ} {ss : List ℕ} (hv : BankSound B V)
    (hc : largeCheck B V first A ss=true) (s : ℕ) (hs:s∈ss) :
    (A-(first+2*s)).Prime ∧ first+2*s≤A := by
  have h:=List.all_eq_true.mp hc s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨bankTest_sound hv h.2,h.1⟩

/-- A binary-or-previous strip can be joined without ever assuming the stronger
binary assertion at any of its arguments. -/
theorem extend {A W : ℕ} (he : Even A) (start : BinaryOrPrevious (A-2))
    (hb : ∀ i<W, Two (A+2*i) ∨ Two (A+2*i-2)) :
    BinaryOrPrevious (A+2*W-2) := by
  intro n hn h4 htop
  by_cases h : n<A
  · apply start _ hn h4
    obtain ⟨a,ha⟩:=he
    obtain ⟨k,hk⟩:=hn
    omega
  · have ht : A+2*((n-A)/2)=n := by
      obtain ⟨a,ha⟩:=he
      obtain ⟨k,hk⟩:=hn
      omega
    simpa only [ht] using hb ((n-A)/2) (by omega)
#print axioms block_sound
end R32S0Four.Dense

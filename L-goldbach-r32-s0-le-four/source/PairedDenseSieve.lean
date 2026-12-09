import PairedDenseKernel
import Mathlib.Tactic.Ring
namespace R32S0Four.Dense

/-- Indicator of the first 2^k multiples of d; shifts entirely beyond width are
skipped so the kernel never constructs a huge out-of-window intermediate. -/
def period (d U : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let old := period d U k
    if d*2^k<U then old ||| (old <<< (d*2^k)) else old

theorem period_covers (d U k j : ℕ) (hj : j<2^k) (hw : d*j<U) :
    (period d U k).testBit (d*j)=true := by
  induction k generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    simp [this,period]
  | succ k ih =>
    rw [pow_succ] at hj
    by_cases h : j<2^k
    · have hold := ih j h hw
      simp only [period]
      split
      · simp [Nat.testBit_or,hold]
      · exact hold
    · have hcut : d*2^k<U := (Nat.mul_le_mul_left d (by omega : 2^k≤j)).trans_lt hw
      have hrest : d*(j-2^k)=d*j-d*2^k := Nat.mul_sub d j (2^k)
      have hl := ih (j-2^k) (by omega) (by omega)
      simp only [period,if_pos hcut,Nat.testBit_or,Bool.or_eq_true]
      right
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.mul_le_mul_left d (by omega),hrest ▸ hl⟩

/-- For an odd d, the index (d-3)/2+d*j corresponds to q=d*(2*j+1).
Small primes up to the screening bound may be omitted; false negatives are harmless. -/
def marked (U K : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => ((period d U K) <<< ((d-3)/2)) ||| marked U K ds

theorem mark_hit {U K d j : ℕ} (ds : List ℕ) (hd : d∈ds)
    (hj : j<2^K) (hw : d*j<U) :
    (marked U K ds).testBit ((d-3)/2+d*j)=true := by
  induction ds with
  | nil => simp at hd
  | cons a rest ih =>
    simp only [marked,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hd with h|h
    · subst a
      left
      simpa [Nat.testBit_shiftLeft] using period_covers d U K j hj hw
    · exact Or.inr (ih h)

theorem small_source_of_sieve {B U K bits : ℕ} (ds : List ℕ)
    (hbound : 3+2*U≤(B+1)^2) (hsize : U≤2^K)
    (hall : ∀ p, p.Prime → p≠2 → p≤B → p∈ds)
    (hs : bits<2^U) (hclean : bits &&& marked U K ds=0) : Source 3 bits := by
  intro i hbit
  have hi : i<U := by
    by_contra! hi
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hi
    have he := Nat.testBit_eq_false_of_lt (hs.trans_le hp)
    rw [he] at hbit
    contradiction
  let n := 3+2*i
  change n.Prime
  by_contra hc
  let p := n.minFac
  have h2 : 2≤n := by dsimp [n]; omega
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : p≠2 := by
    intro h
    have hdvd := Nat.minFac_dvd n
    change p∣n at hdvd
    rw [h] at hdvd
    obtain ⟨v,hv⟩:=hdvd
    dsimp [n] at hv
    omega
  have pbound : p≤B := by
    have hsq : p^2≤n := Nat.minFac_sq_le_self (by omega) hc
    have hn : n<(B+1)^2 := by dsimp [n]; omega
    by_contra! h
    have := Nat.pow_le_pow_left (show B+1≤p by omega) 2
    omega
  obtain ⟨a,ha⟩ := hprime.odd_of_ne_two hp2
  obtain ⟨q,hq⟩ := (show p∣n from Nat.minFac_dvd _)
  have ho : q%2=1 := by
    have hr := congrArg (fun x : ℕ => x%2) hq
    have hpodd : p%2=1 := by omega
    change (3+2*i)%2=(p*q)%2 at hr
    rw [Nat.mul_mod,hpodd,one_mul,Nat.mod_mod] at hr
    omega
  let j := q/2
  have hq' : q=2*j+1 := by dsimp [j]; omega
  have hprod : p*q=p+2*(p*j) := by rw [hq']; ring
  have he : i=(p-3)/2+p*j := by
    dsimp [n] at hq
    have h3 := hprime.two_le
    omega
  have hwu : p*j<U := by omega
  have hju : j<U := (Nat.le_mul_of_pos_left j hprime.pos).trans_lt hwu
  have hbad := mark_hit ds (hall p hprime hp2 pbound) (hju.trans_le hsize) hwu
  rw [←he] at hbad
  have hh := congrArg (fun z : ℕ => z.testBit i) hclean
  simp [Nat.testBit_and,hbit,hbad] at hh

def oddDivs (B : ℕ) : List ℕ := (List.range (B+1)).filter (fun p => 3≤p ∧ p%2=1)
theorem oddDivs_cover (B p : ℕ) (hp : p.Prime) (h2 : p≠2) (hb : p≤B) : p∈oddDivs B := by
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two h2
  have h := hp.two_le
  simp [oddDivs,show p<B+1 by omega,show 3≤p by omega,show p%2=1 by omega]
#print axioms small_source_of_sieve
end R32S0Four.Dense

import PairedDenseSieve
namespace R32S0Four.Dense
def divMark (U K d : ℕ) := (period d U K) <<< ((d-3)/2)
def Clear (bits U K start len : ℕ) : Prop :=
  ∀ d, start≤d → d<start+len → 3≤d → d%2=1 → bits &&& divMark U K d=0
def clearOne (bits U K d : ℕ) :=
  if 3≤d ∧ d%2=1 then decide (bits &&& divMark U K d=0) else true
def clearTests (bits U K : ℕ) : ℕ → ℕ → Bool
  | _,0 => true
  | a,l+1 => clearOne bits U K a && clearTests bits U K (a+1) l

theorem clear_of_tests {bits U K a l : ℕ} (h : clearTests bits U K a l=true) :
    Clear bits U K a l := by
  induction l generalizing a with
  | zero => intro d h1 h2; omega
  | succ l ih =>
    simp only [clearTests,Bool.and_eq_true] at h
    intro d h1 h2 h3 ho
    by_cases he:d=a
    · subst d
      simpa only [clearOne,if_pos (And.intro h3 ho),decide_eq_true_eq] using h.1
    · exact ih h.2 _ (by omega) (by omega) h3 ho

theorem joinClear {bits U K a l r : ℕ} (x : Clear bits U K a l)
    (y : Clear bits U K (a+l) r) : Clear bits U K a (l+r) := by
  intro d ha htop h3 ho
  by_cases h:d<a+l
  · exact x d ha h h3 ho
  · exact y d (by omega) (by omega) h3 ho

theorem marked_witness {U K i : ℕ} (ds : List ℕ) (h:(marked U K ds).testBit i=true) :
    ∃ d∈ds, (divMark U K d).testBit i=true := by
  induction ds with
  | nil => simp [marked] at h
  | cons d ds ih =>
    simp only [marked,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨d,List.mem_cons_self,h⟩
    · obtain ⟨e,he,hm⟩:=ih h
      exact ⟨e,List.mem_cons_of_mem _ he,hm⟩

theorem small_source_of_clears {B U K bits : ℕ}
    (hbound : 3+2*U≤(B+1)^2) (hsize : U≤2^K)
    (hs : bits<2^U) (hclear : Clear bits U K 0 (B+1)) : Source 3 bits := by
  apply small_source_of_sieve (oddDivs B) hbound hsize (oddDivs_cover B) hs
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_and]
  cases hb : bits.testBit i with
  | false => simp
  | true =>
    cases hm : (marked U K (oddDivs B)).testBit i with
    | false => simp
    | true =>
      obtain ⟨d,hd,hdm⟩:=marked_witness _ hm
      simp only [oddDivs,List.mem_filter,List.mem_range,decide_eq_true_eq] at hd
      have hc:=congrArg (fun n : ℕ => n.testBit i) (hclear d (by omega) (by omega) hd.2.1 hd.2.2)
      simp [Nat.testBit_and,hb,hdm] at hc
#print axioms small_source_of_clears
end R32S0Four.Dense

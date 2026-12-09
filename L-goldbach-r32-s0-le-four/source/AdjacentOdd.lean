import FourPrimeReduction
namespace R32S0Four

/-- One or three primes suffice at the odd argument or its preceding odd neighbor. -/
def Adjacent (n : ℕ) : Prop := n.Prime ∨ (n - 2).Prime ∨ Three n ∨ Three (n-2)

private theorem normalize (l : List ℕ) (hp : ∀ p ∈ l, p = 0 ∨ p.Prime) :
    ∃ s : List ℕ, s.length ≤ l.length ∧ (∀ p ∈ s, p.Prime) ∧ s.sum = l.sum := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hp
    obtain ⟨s,hlen,hm,hs⟩ := ih hp.2
    rcases hp.1 with rfl | ha
    · exact ⟨s, by simp only [List.length_cons]; omega, hm, by simpa using hs⟩
    · exact ⟨a::s, by simp [hlen], List.forall_mem_cons.mpr ⟨ha,hm⟩, by simp [hs]⟩

private theorem adjacent_from_list {n : ℕ} (ho : Odd n) (l : List ℕ)
    (hl : l.length ≤ 4) (hp : ∀ p ∈ l, p.Prime) (hs : l.sum = n) : Adjacent n := by
  obtain ⟨k,hk⟩ := ho
  rcases l with _ | ⟨a,l⟩
  · simp only [List.sum_nil] at hs; omega
  have ha := (List.forall_mem_cons.mp hp).1
  rcases l with _ | ⟨b,l⟩
  · simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    exact Or.inl (hs ▸ ha)
  have hb := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hp).2).1
  rcases l with _ | ⟨c,l⟩
  · simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    apply Or.inr; apply Or.inl
    rcases ha.eq_two_or_odd with h | hao
    · rwa [show n-2 = b by omega]
    rcases hb.eq_two_or_odd with h | hbo
    · rwa [show n-2 = a by omega]
    · omega
  have hc := (List.forall_mem_cons.mp (List.forall_mem_cons.mp (List.forall_mem_cons.mp hp).2).2).1
  rcases l with _ | ⟨d,l⟩
  · simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    exact Or.inr (Or.inr (Or.inl ⟨a,b,c,ha,hb,hc,by omega⟩))
  have hd := (List.forall_mem_cons.mp (List.forall_mem_cons.mp
    (List.forall_mem_cons.mp (List.forall_mem_cons.mp hp).2).2).2).1
  rcases l with _ | ⟨e,l⟩
  · simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    apply Or.inr; apply Or.inr; apply Or.inr
    rcases ha.eq_two_or_odd with h | hao
    · exact ⟨b,c,d,hb,hc,hd,by omega⟩
    rcases hb.eq_two_or_odd with h | hbo
    · exact ⟨a,c,d,ha,hc,hd,by omega⟩
    rcases hc.eq_two_or_odd with h | hco
    · exact ⟨a,b,d,ha,hb,hd,by omega⟩
    rcases hd.eq_two_or_odd with h | hdo
    · exact ⟨a,b,c,ha,hb,hc,by omega⟩
    · omega
  · simp only [List.length_cons] at hl; omega

theorem adjacent_of_four {n : ℕ} (ho : Odd n) (h : Four n) : Adjacent n := by
  obtain ⟨l,h4,hm,hs⟩ := h
  obtain ⟨s,hlen,hp,he⟩ := normalize l hm
  exact adjacent_from_list ho s (hlen.trans h4) hp (he.trans hs)

private theorem singleton {p : ℕ} (hp : p.Prime) : Four p := by
  exact ⟨[p], by simp, by simpa using (Or.inr hp : p = 0 ∨ p.Prime), by simp⟩

private theorem pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Four (p+q) := by
  exact ⟨[p,q],by simp,by simp [hp,hq],by simp⟩

theorem adjacent_implies_frozen (h : ∀ n, 7 ≤ n → Odd n → Adjacent n) :
    ∀ n, 2 ≤ n → Four n := by
  intro n h2
  by_cases h10 : n < 10
  · exact tiny n h2 h10
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k,hk⟩ := he
    have ho' : Odd (n-3) := ⟨k-2,by omega⟩
    rcases h (n-3) (by omega) ho' with h | h | h | h
    · have t := pair Nat.prime_three h
      rwa [show 3+(n-3) = n by omega] at t
    · have t := pair (by decide : Nat.Prime 5) h
      rwa [show 5+(n-3-2) = n by omega] at t
    · have t := add_prime_to_three Nat.prime_three h
      rwa [show 3+(n-3) = n by omega] at t
    · have t := add_prime_to_three (by decide : Nat.Prime 5) h
      rwa [show 5+(n-3-2) = n by omega] at t
  · rcases h n (by omega) ho with h | h | h | h
    · exact singleton h
    · have t := pair Nat.prime_two h
      rwa [show 2+(n-2) = n by omega] at t
    · exact from_three h
    · have t := add_prime_to_three Nat.prime_two h
      rwa [show 2+(n-2) = n by omega] at t

/-- Exact alternative to proving Helfgott's theorem at every individual odd number. -/
theorem frozen_iff_adjacent :
    (∀ n, 2 ≤ n → Four n) ↔ ∀ n, 7 ≤ n → Odd n → Adjacent n := by
  constructor
  · intro h n h7 ho
    exact adjacent_of_four ho (h n (by omega))
  · exact adjacent_implies_frozen

#print axioms frozen_iff_adjacent
end R32S0Four

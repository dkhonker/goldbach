module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Nat.Even
@[expose] public section
namespace R32S0Four
namespace BridgePure
abbrev Four (n : ℕ) := ∃ l : List ℕ,l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n
abbrev Two (n : ℕ) := ∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p+q=n
abbrev Three (n : ℕ) := ∃ p q r : ℕ,p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=n
theorem addnone {p q r n : ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime) (hn:p+q+r=n) : Four n := by
  refine ⟨[p,q,r],by simp,?_,?_⟩
  · intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact Or.inr (by assumption)
  · simpa only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using hn
theorem addone {t p q r n : ℕ} (ht:t.Prime) (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (hn:t+p+q+r=n) : Four n := by
  refine ⟨[t,p,q,r],by simp,?_,?_⟩
  · intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact Or.inr (by assumption)
  · simpa only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using hn
theorem adjacent {B n : ℕ} (ho : Odd n)
    (pairs : ∀ m : ℕ,Even m → 4≤m → m≤B → Two m ∨ Two (m-2))
    (win : ∃ p : ℕ,p.Prime ∧ Odd p ∧ p+4≤n ∧ n-p≤B) : Three n ∨ Three (n-2) := by
  obtain ⟨p,hp,⟨j,hj⟩,hl,hu⟩:=win
  obtain ⟨k,hk⟩:=ho
  rcases pairs (n-p) ⟨k-j,by omega⟩ (by omega) hu with ⟨q,r,hq,hr,h⟩|⟨q,r,hq,hr,h⟩
  · exact Or.inl ⟨p,q,r,hp,hq,hr,by omega⟩
  · exact Or.inr ⟨p,q,r,hp,hq,hr,by omega⟩
end BridgePure
open BridgePure
theorem nat_only_paired_fold {L A E B : ℕ} (room : L+3≤A) (ten : 10≤A)
    (old : ∀ n : ℕ, 2≤n → n≤A → BridgePure.Four n)
    (pairs : ∀ m : ℕ, Even m → 4≤m → m≤B → BridgePure.Two m ∨ BridgePure.Two (m-2))
    (windows : ∀ n : ℕ, Odd n → L<n → n≤E → ∃ p : ℕ,p.Prime ∧ Odd p ∧ p+4≤n ∧ n-p≤B) :
    ∀ n : ℕ, 2≤n → n≤E → BridgePure.Four n := by
  intro n h2 hu;by_cases low:n≤A
  · exact old n h2 low
  rcases Nat.even_or_odd n with ⟨k,hk⟩|ho
  · have ho : Odd (n-3) := ⟨k-2,by omega⟩
    rcases adjacent ho pairs (windows (n-3) ho (by omega) (by omega)) with ⟨p,q,r,hp,hq,hr,h⟩|⟨p,q,r,hp,hq,hr,h⟩
    · exact addone Nat.prime_three hp hq hr (by omega)
    · exact addone (by decide : Nat.Prime 5) hp hq hr (by omega)
  · rcases adjacent ho pairs (windows n ho (by omega) hu) with ⟨p,q,r,hp,hq,hr,h⟩|⟨p,q,r,hp,hq,hr,h⟩
    · exact addnone hp hq hr h
    · exact addone Nat.prime_two hp hq hr (by omega)
end R32S0Four

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
namespace GoldbachWork

/-- Trim a progression to the first and last selected index.  If the
selected points lie in the analytic window, all intermediate points do.
This avoids describing the whole endpoint-rounded intersection. -/
theorem trim_progression_to_window
    (s : Finset ℕ) (hs : s.Nonempty) (t : ℕ) (hst : s ⊆ Finset.range t)
    (a d l u : ℤ) (hd : 0≤d)
    (hwindow : ∀ i∈s, l ≤ a+(i:ℤ)*d ∧ a+(i:ℤ)*d ≤ u) :
    ∃ k n : ℕ, 1≤n ∧ n≤t ∧
      (∀ i∈s, k≤i ∧ i-k<n) ∧
      (∀ j<n, l≤a+((k+j:ℕ):ℤ)*d ∧ a+((k+j:ℕ):ℤ)*d≤u) := by
  let k := s.min' hs
  let m := s.max' hs
  have hk : k∈s := Finset.min'_mem s hs
  have hm : m∈s := Finset.max'_mem s hs
  have hmin (i : ℕ) (hi : i∈s) : k≤i := Finset.min'_le s i hi
  have hmax (i : ℕ) (hi : i∈s) : i≤m := Finset.le_max' s i hi
  have hkm := hmin m hm
  have hmt := Finset.mem_range.mp (hst hm)
  let n := m-k+1
  refine ⟨k,n,by dsimp [n]; omega, by dsimp [n]; omega, ?_, ?_⟩
  · intro i hi
    have h₁ := hmin i hi
    have h₂ := hmax i hi
    exact ⟨h₁, by dsimp [n]; omega⟩
  · intro j hj
    have h₁ : k≤k+j := by omega
    have h₂ : k+j≤m := by dsimp [n] at hj; omega
    have h₁' : (k:ℤ)≤((k+j:ℕ):ℤ) := by exact_mod_cast h₁
    have h₂' : ((k+j:ℕ):ℤ)≤(m:ℤ) := by exact_mod_cast h₂
    exact ⟨(hwindow k hk).1.trans
        (add_le_add (le_refl a) (mul_le_mul_of_nonneg_right h₁' hd)),
      (add_le_add (le_refl a) (mul_le_mul_of_nonneg_right h₂' hd)).trans (hwindow m hm).2⟩

end GoldbachWork

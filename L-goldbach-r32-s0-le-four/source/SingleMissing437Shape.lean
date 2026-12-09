module
public import NatOnlyPairedFoldSeal
public import SideTail.TernaryGoldbach.Statement
import SquareWindowGenericSeal
import PairedUnit3Geometry
@[expose] public section
namespace R32S0Four
theorem progressive_checked_finite_prefix (rh : RiemannHypothesis) (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n) (B H : ℕ)
    (top : H≤10^27) (he : Even B) (hw : 126.2*Real.sqrt (H:ℝ)+2≤(B:ℝ))
    (cert : ∀ m : ℕ, Even m → 4≤m → m≤B →
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m-2)) :
    ∀ n : ℕ, 2≤n → n≤H → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n :=
  nat_only_paired_fold (L:=10^15+4) (A:=1225000000000000) (E:=H) (B:=B)
    (by norm_num) (by norm_num) head cert
    (fun n ho hl hu => sqrtWindow_large_sealed rh (H:=H) (B:=B) top he hw (n:=n) ho hl hu)
/-- The finite assumption permits one failed binary Goldbach integer, provided the
preceding even integer works. It does not assume binary Goldbach on the whole input. -/
theorem four_single_finite_shape (rh : RiemannHypothesis) (head : ∀ n : ℕ, 2≤n → n≤1225000000000000 → BridgePure.Four n)
    (tail : ∀ n : ℕ, 9520743728502048921≤n →
        ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n)
    (cert : ∀ m : ℕ, Even m → 4≤m → m≤389398964796 →
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m-2)) :
    ∀ n : ℕ, 2≤n → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l,p=0 ∨ p.Prime) ∧ l.sum=n := by
  have headRange := progressive_checked_finite_prefix rh head 389398964796 9520743728502048921 (by norm_num)
    (by decide) paired_width_exp437 cert
  intro n h2
  by_cases h : n≤9520743728502048921
  · exact headRange n h2 h
  · exact tail n (by omega)
end R32S0Four

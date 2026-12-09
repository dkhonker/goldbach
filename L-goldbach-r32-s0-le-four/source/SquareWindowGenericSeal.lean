module
public import SideTail.TernaryGoldbach.Statement
import PostSqrtWindow
@[expose] public section
namespace R32S0Four
theorem sqrtWindow_large_sealed (rh : RiemannHypothesis) {H B : ℕ}
    (ht : H ≤ 10^27) (hbe : Even B)
    (hw : 126.2*Real.sqrt (H:ℝ) + 2 ≤ (B:ℝ)) {n : ℕ}
    (hn : Odd n) (hs : 10^15+4<n) (htop : n≤H) :
    ∃ p, Nat.Prime p ∧ Odd p ∧ p+4≤n ∧ n-p≤B := sqrtWindow_large rh ht hbe hw hn hs htop
end R32S0Four

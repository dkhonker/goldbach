module
public import SideGap.PrimeInterval
@[expose] public section

namespace R32S0Four
/-- Above the finite ladder, the source-verified prime window at x=n-4.
The adjacent-even allowance asks for no primality of the residual itself. -/
theorem sqrtWindow_large (rh : RiemannHypothesis) {H B : ℕ}
    (ht : H ≤ 10^27) (hbe : Even B)
    (hw : 126.2*Real.sqrt (H:ℝ) + 2 ≤ (B:ℝ)) {n : ℕ}
    (hn : Odd n) (hs : 10^15+4<n) (htop : n≤H) :
    ∃ p, Nat.Prime p ∧ Odd p ∧ p+4≤n ∧ n-p≤B := by
  let x : ℝ := n-4
  have hx : (10:ℝ)^15 ≤ x := by
    have h : (10:ℝ)^15 + 4 < n := by exact_mod_cast hs
    dsimp [x]; linarith
  have hX : x ≤ (H:ℝ) := by
    have h : (n:ℝ) ≤ H := by exact_mod_cast htop
    dsimp [x]; linarith
  obtain ⟨p,hp,hl,hu⟩ := TernaryGoldbach.Explicit.exists_prime_in_sqrt_interval rh
    (show 1e15 ≤ x by norm_num at hx ⊢; exact hx)
    (show x ≤ 1e27 by norm_num; exact hX.trans (by exact_mod_cast ht))
  have h4 : p+4 ≤ n := by exact_mod_cast (show (p:ℝ)+4 ≤ n by dsimp [x] at hu; linarith)
  have hdiff : n<p+B+2 := by
    have hroot := Real.sqrt_le_sqrt hX
    exact_mod_cast (show (n:ℝ)<p+B+2 by dsimp [x] at hl hroot; linarith)
  have hop : Odd p := hp.odd_of_ne_two (by
    intro hp2; subst p
    have hnn : 126.2*Real.sqrt x ≤ x-3 := by
      have hroot : (1000:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
      have hsq := Real.sq_sqrt (show 0≤x by linarith)
      nlinarith [mul_nonneg (show 0≤Real.sqrt x-1000 by linarith) (Real.sqrt_nonneg x)]
    norm_num at hl
    linarith)
  refine ⟨p,hp,hop,h4,?_⟩
  obtain ⟨a,ha⟩ := Nat.Odd.sub_odd hn hop
  obtain ⟨b,hb⟩ := hbe
  omega

theorem sqrtWindow_large_2e19 (rh : RiemannHypothesis) {n : ℕ}
    (hn : Odd n) (hs : 10^15+4<n) (htop : n≤2*10^19) :
    ∃ p, Nat.Prime p ∧ Odd p ∧ p+4≤n ∧ n-p≤564383557524 := by
  apply sqrtWindow_large rh (H:=2*10^19) (B:=564383557524) (by norm_num) (by decide) _ hn hs htop
  have h : Real.sqrt ((2*10^19:ℕ):ℝ) ≤ 4472135955 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  push_cast at h ⊢
  linarith only [h]
#print axioms sqrtWindow_large_2e19
end R32S0Four

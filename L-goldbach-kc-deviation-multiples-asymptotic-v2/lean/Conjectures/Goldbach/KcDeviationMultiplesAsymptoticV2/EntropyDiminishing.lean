import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerLawConditionalSum
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyMarkovChannel
import Mathlib.Algebra.BigOperators.Field
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

private theorem shift_channel_total (X Y : IntegerLaw) (x : ℤ) (hx : x∈X.support) :
    ∑ s∈(X.convolve Y).support, Y.atPoint (s-x) = 1 := by
  classical
  let F := Y.support.image (fun y => x+y)
  have hF : F ⊆ (X.convolve Y).support := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [convolve_support]
    exact Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩
  calc
    _ = ∑ s∈F, Y.atPoint (s-x) := by
      symm
      refine Finset.sum_subset hF (fun s _ hn => ?_)
      have hs : s-x∉Y.support := fun hi => hn
        (Finset.mem_image.mpr ⟨s-x,hi,by omega⟩)
      simp [atPoint,hs]
    _ = ∑ y∈Y.support, Y.mass y := by
      dsimp [F]
      rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
      exact Finset.sum_congr rfl fun y hy => by
        rw [show x+y-x=y by omega]; simp [atPoint,hy]
    _ = 1 := Y.total

private theorem convolution_shift_fiber (X Y Z : IntegerLaw) {x t : ℤ}
    (hx : x∈X.support) :
    (∑ s∈(X.convolve Y).support, Y.atPoint (s-x)*Z.atPoint (t-s)) =
      (Y.convolve Z).mass (t-x) := by
  classical
  let F := Y.support.image (fun y => x+y)
  have hF : F ⊆ (X.convolve Y).support := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [convolve_support]
    exact Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩
  calc
    _ = ∑ s∈F, Y.atPoint (s-x)*Z.atPoint (t-s) := by
      symm
      refine Finset.sum_subset hF (fun s _ hn => ?_)
      have hs : s-x∉Y.support := fun hi => hn
        (Finset.mem_image.mpr ⟨s-x,hi,by omega⟩)
      simp [atPoint,hs]
    _ = ∑ y∈Y.support, Y.mass y*Z.atPoint ((t-x)-y) := by
      dsimp [F]
      rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
      exact Finset.sum_congr rfl fun y hy => by
        rw [show x+y-x=y by omega,show t-(x+y)=(t-x)-y by omega]
        simp only [atPoint,if_pos hy]
    _ = _ := (convolve_mass_left Y Z (t-x)).symm

/-- The stochastic shift channel Y→Y+Z turns the conditional law of the
first summand into the corresponding law of the later sum. -/
theorem condFirst_after_independent_shift (X Y Z : IntegerLaw) {tty x : ℤ}
    (ht : tty∈((X.convolve Y).convolve Z).support) (hx : x∈X.support) :
    (∑ s∈(X.convolve Y).support,
      (((X.convolve Y).mass s*Z.atPoint (tty-s))/((X.convolve Y).convolve Z).mass tty) *
        X.condFirst Y s x) =
      X.condFirst (Y.convolve Z) tty x := by
  let den := ((X.convolve Y).convolve Z).mass tty
  calc
    _ = (∑ s∈(X.convolve Y).support,
        ((X.convolve Y).mass s*X.condFirst Y s x)*Z.atPoint (tty-s))/den := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = (X.mass x * ∑ s∈(X.convolve Y).support,
        Y.atPoint (s-x)*Z.atPoint (tty-s))/den := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by rw [condFirst_num_factor X Y hx]; ring
    _ = _ := by
      rw [convolution_shift_fiber X Y Z hx]
      unfold condFirst
      rw [convolve_atPoint_eq_mass]
      dsimp [den]
      rw [convolve_assoc_mass X Y Z _ ht]

theorem conditionalEntropy_increases_under_independent_shift (X Y Z : IntegerLaw) :
    X.conditionalSumEntropy Y ≤ X.conditionalSumEntropy (Y.convolve Z) := by
  let S := (X.convolve Y).support
  let O := ((X.convolve Y).convolve Z).support
  have h := finite_markov_channel_increases_conditional_entropy S X.support O
    (X.convolve Y).mass (X.condFirst Y) (fun s t => Z.atPoint (t-s))
    (X.convolve Y).nonneg (fun s hs x hx => condFirst_nonneg X Y hs hx)
    (fun _ _ _ _ => atPoint_nonneg _ _) (fun s hs => shift_channel_total (X.convolve Y) Z s hs)
  dsimp only at h
  have hM (t : ℤ) : (∑ s∈S, (X.convolve Y).mass s*Z.atPoint (t-s)) =
      ((X.convolve Y).convolve Z).mass t := (convolve_mass_left (X.convolve Y) Z t).symm
  simp only [hM] at h
  unfold conditionalSumEntropy
  have hEq : (∑ t∈O, ((X.convolve Y).convolve Z).mass t*
      finiteEntropy X.support (fun x => ∑ s∈S, ((X.convolve Y).mass s*Z.atPoint (t-s)) /
        ((X.convolve Y).convolve Z).mass t * X.condFirst Y s x)) =
       ∑ t∈(X.convolve (Y.convolve Z)).support,
        (X.convolve (Y.convolve Z)).mass t*finiteEntropy X.support (X.condFirst (Y.convolve Z) t) := by
    rw [← convolve_assoc_support X Y Z]
    apply Finset.sum_congr rfl
    intro t ht
    rw [convolve_assoc_mass X Y Z t ht]
    congr 1
    unfold finiteEntropy
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    rw [← convolve_assoc_mass X Y Z t ht]
    exact condFirst_after_independent_shift X Y Z ht hx
  exact h.trans_eq hEq

/-- The actual entropy increment of adding an independent law cannot
increase after adding more independent smoothing. -/
theorem entropy_increment_diminishes (X Y Z : IntegerLaw) :
    ((X.convolve Y).convolve Z).entropy-(Y.convolve Z).entropy ≤
      (X.convolve Y).entropy-Y.entropy := by
  rw [convolve_assoc_entropy]
  have h := conditionalEntropy_increases_under_independent_shift X Y Z
  have hl := condFirst_entropy_chain X Y
  have hr := condFirst_entropy_chain X (Y.convolve Z)
  linarith only [h,hl,hr]

end IntegerLaw
end GoldbachWork

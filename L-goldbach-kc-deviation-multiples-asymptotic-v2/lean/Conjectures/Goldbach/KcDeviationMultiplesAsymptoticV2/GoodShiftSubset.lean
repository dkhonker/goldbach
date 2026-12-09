import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteEntropy
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.FiniteDivergence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyMixtureKL
namespace GoldbachWork
open scoped BigOperators

/-- A small entropy gain in a finite mixture yields a half-mass subset of
good rows whose pairwise probability overlaps are all at least one half.
This is the KL/Markov step for all translates of the smoothed law. -/
theorem good_shift_subset_from_entropy_gain {ι κ : Type}
    (A : Finset ι) (J : Finset κ) (w : ι → ℝ) (q : ι → κ → ℝ)
    (hw : ∀ i∈A, 0<w i) (hw1 : ∑ i∈A, w i=1)
    (hq : ∀ i∈A, ∀ j∈J, 0≤q i j) (hq1 : ∀ i∈A, ∑ j∈J, q i j=1)
    (hgain : finiteEntropy J (fun j => ∑ i∈A, w i*q i j) -
      ∑ i∈A, w i*finiteEntropy J (q i) ≤ 1/32) :
    ∃ S ⊆ A, (1:ℝ)/2≤∑ i∈S, w i ∧
      ∀ a∈S, ∀ b∈S, (1:ℝ)/2≤∑ j∈J, min (q a j) (q b j) := by
  classical
  let r j := ∑ i∈A, w i*q i j
  let d i := finiteKL J (q i) r
  have hr : ∀ j∈J, 0≤r j := fun j hj =>
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (hq i hi j hj))
  have hr1 : ∑ j∈J, r j=1 := by
    change ∑ j∈J, ∑ i∈A, w i*q i j=1
    rw [Finset.sum_comm, ← hw1]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_sum,hq1 i hi,mul_one]
  have hs (i : ι) (hi : i∈A) (j : κ) (hj : j∈J) (hp : 0<q i j) : 0<r j := by
    have h := Finset.single_le_sum (s := A) (f := fun i => w i*q i j)
      (fun i hi => mul_nonneg (hw i hi).le (hq i hi j hj)) hi
    exact (mul_pos (hw i hi) hp).trans_le h
  have hd (i : ι) (hi : i∈A) : 0≤d i := by
    have hn := finite_kl_controls_l1 J (q i) r (hq i hi) hr (hq1 i hi) hr1 (hs i hi)
    linarith only [hn,sq_nonneg (∑ j∈J, |q i j-r j|)]
  have hmean : ∑ i∈A, w i*d i ≤ 1/32 := by
    have heq := mixture_kl_gain A J w q (fun i hi => (hw i hi).le) hq
    change (∑ i∈A, w i*d i) = finiteEntropy J r -
      ∑ i∈A, w i*finiteEntropy J (q i) at heq
    exact heq.trans_le hgain
  let S := A.filter (fun i => d i≤1/16)
  have hmass : (1:ℝ)/2≤∑ i∈S, w i := by
    apply half_mass_sublevel A w d (1/16) (by norm_num) (fun i hi => (hw i hi).le) hd hw1
    norm_num
    exact hmean
  refine ⟨S,Finset.filter_subset _ _,hmass,?_⟩
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  exact finite_kl_common_mass J (q a) (q b) r
    (hq a ha'.1) (hq b hb'.1) hr (hq1 a ha'.1) (hq1 b hb'.1) hr1
    (hs a ha'.1) (hs b hb'.1) ha'.2 hb'.2

/-- Zero-weight rows may be discarded before applying the same
probabilistic smoothing lemma; they cannot change any averaged quantity. -/
theorem good_shift_subset_allow_zero {ι κ : Type}
    (A : Finset ι) (J : Finset κ) (w : ι → ℝ) (q : ι → κ → ℝ)
    (hw : ∀ i∈A, 0≤w i) (hw1 : ∑ i∈A, w i=1)
    (hq : ∀ i∈A, ∀ j∈J, 0≤q i j) (hq1 : ∀ i∈A, ∑ j∈J, q i j=1)
    (hgain : finiteEntropy J (fun j => ∑ i∈A, w i*q i j) -
      ∑ i∈A, w i*finiteEntropy J (q i) ≤ 1/32) :
    ∃ S ⊆ A, (1:ℝ)/2≤∑ i∈S, w i ∧
      ∀ a∈S, ∀ b∈S, (1:ℝ)/2≤∑ j∈J, min (q a j) (q b j) := by
  classical
  let B := A.filter (fun i => 0<w i)
  have hBA : B⊆A := Finset.filter_subset _ _
  have hdrop (f : ι→ℝ) : (∑ i∈B, w i*f i)=∑ i∈A, w i*f i := by
    apply Finset.sum_subset hBA
    intro i hi hn
    have hz : w i=0 := le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)) (hw i hi)
    rw [hz,zero_mul]
  have hB1 : ∑ i∈B, w i=1 := by simpa only [mul_one,hw1] using hdrop (fun _=>1)
  have he : (fun j => ∑ i∈B, w i*q i j) = (fun j => ∑ i∈A, w i*q i j) :=
    funext fun j => hdrop (fun i => q i j)
  have hBpos : ∀ i∈B, 0<w i := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨S,hS,hm,hov⟩ := good_shift_subset_from_entropy_gain B J w q hBpos hB1
    (fun i hi => hq i (hBA hi)) (fun i hi => hq1 i (hBA hi))
    (by rw [he,hdrop]; exact hgain)
  exact ⟨S,hS.trans hBA,hm,hov⟩

end GoldbachWork

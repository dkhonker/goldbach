import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace GoldbachWork
open scoped Pointwise BigOperators

def translateOverlap (B I : Finset ℤ) (a : ℤ) : ℕ :=
  (B.filter (fun b => b-a∈I)).card

/-- Double counting pairs (b,i) by the translation b-i. -/
theorem sum_translate_overlap (B I : Finset ℤ) :
    (∑ a ∈ B-I, translateOverlap B I a) = B.card * I.card := by
  classical
  simp only [translateOverlap, Finset.card_filter]
  rw [Finset.sum_comm]
  have h (b : ℤ) (hb : b ∈ B) :
      (∑ a ∈ B-I, if b-a∈I then (1:ℕ) else 0) = I.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : (B-I).filter (fun a => b-a∈I) = I.image (fun x => b-x) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_,hi⟩
        exact ⟨b-a,hi,by omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨Finset.sub_mem_sub hb hi, by simpa using hi⟩
    rw [hset, Finset.card_image_of_injective _ (sub_right_injective :
      Function.Injective (fun i : ℤ => b-i))]
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- At least average overlap is attained by one translate. -/
theorem exists_translate_overlap (B I : Finset ℤ) (hB : B.Nonempty) (hI : I.Nonempty) :
    ∃ a : ℤ, B.card*I.card ≤ (B-I).card*translateOverlap B I a := by
  obtain ⟨b,hb⟩ := hB
  obtain ⟨i,hi⟩ := hI
  have hne : (B-I).Nonempty := ⟨b-i, Finset.sub_mem_sub hb hi⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (B-I) (translateOverlap B I) hne
  refine ⟨a,?_⟩
  calc
    _ = ∑ t ∈ B-I, translateOverlap B I t := (sum_translate_overlap B I).symm
    _ ≤ ∑ _t ∈ B-I, translateOverlap B I a := Finset.sum_le_sum hmax
    _ = _ := by simp

/-- Translated subsets have their difference count bounded by the common
difference set. No lattice representation is needed for this step. -/
theorem difference_count_of_translated_subsets (B I Q : Finset ℤ) (x : ℤ)
    (hB : ∀ b ∈ B, b-x∈Q) (hI : I⊆Q) :
    (B-I).card ≤ (Q-Q).card := by
  classical
  let e : ℤ ↪ ℤ := ⟨fun z => z-x, fun a b h => sub_left_injective h⟩
  calc
    _ = ((B-I).map e).card := (Finset.card_map _).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨b,hb,i,hi,rfl⟩ := Finset.mem_sub.mp ht
      have he : e (b-i) = (b-x)-i := by change b-i-x=b-x-i; ring
      rw [he]
      exact Finset.sub_mem_sub (hB b hb) (hI hi)

/-- Exact incidence transfer, keeping the factor 4^r of the convex difference
bound explicit. -/
theorem translate_incidence_of_small_difference (r : ℕ) (B I Q : Finset ℤ) (x : ℤ)
    (hBne : B.Nonempty) (hIne : I.Nonempty)
    (hB : ∀ b ∈ B, b-x∈Q) (hI : I⊆Q)
    (hsmall : (Q-Q).card ≤ 4^r*Q.card) :
    ∃ a : ℤ, (B.card:ℝ)*(I.card:ℝ)/((4:ℝ)^r*(Q.card:ℝ)) ≤
      (translateOverlap B I a:ℝ) := by
  obtain ⟨a,hmax⟩ := exists_translate_overlap B I hBne hIne
  have hQ : (0:ℝ)<Q.card := by exact_mod_cast (hIne.mono hI).card_pos
  have hs := (difference_count_of_translated_subsets B I Q x hB hI).trans hsmall
  refine ⟨a,(div_le_iff₀ (by positivity : 0<(4:ℝ)^r*(Q.card:ℝ))).mpr ?_⟩
  have hmul := hmax.trans (Nat.mul_le_mul_right (translateOverlap B I a) hs)
  rw [mul_comm (translateOverlap B I a:ℝ)]
  exact_mod_cast hmul

end GoldbachWork

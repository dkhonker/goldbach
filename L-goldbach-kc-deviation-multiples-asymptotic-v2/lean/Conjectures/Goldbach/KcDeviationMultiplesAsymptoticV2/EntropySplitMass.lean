import Mathlib.Algebra.BigOperators.Field
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropySubsetSize
import Mathlib.Algebra.BigOperators.Fin
namespace GoldbachWork
open scoped BigOperators

/-- Entropy bound for a finite sub-probability mass, including mass zero. -/
theorem entropy_le_mass_log_card {ι : Type} (S : Finset ι) (p : ι→ℝ)
    (hp : ∀ x∈S, 0≤p x) :
    let w := ∑ x∈S, p x
    (∑ x∈S, Real.negMulLog (p x)) ≤ w*Real.log (S.card:ℝ)+Real.negMulLog w := by
  intro w
  by_cases hw0 : w=0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hw0
    rw [hw0,zero_mul,Real.negMulLog_zero,add_zero]
    exact le_of_eq (Finset.sum_eq_zero (fun x hx => by rw [hz x hx,Real.negMulLog_zero]))
  · have hw : 0<w := lt_of_le_of_ne (Finset.sum_nonneg hp) (Ne.symm hw0)
    have hne : S.Nonempty := by
      by_contra! h
      exact hw0 (show (∑ x∈S, p x)=0 by rw [h,Finset.sum_empty])
    have hsum : ∑ x∈S, p x/w=1 := by rw [← Finset.sum_div]; exact div_self hw0
    have h := entropy_le_log_card S hne (fun x => p x/w)
      (fun x hx => div_nonneg (hp x hx) hw.le) hsum
    have ha : (∑ x∈S, Real.negMulLog (p x)) =
        Real.negMulLog w + w*(∑ x∈S, Real.negMulLog (p x/w)) := by
      calc
        _ = ∑ x∈S, (p x/w * Real.negMulLog w + w*Real.negMulLog (p x/w)) := by
          apply Finset.sum_congr rfl
          intro x _
          have he : p x=w*(p x/w) := by field_simp
          conv_lhs => rw [he]
          exact Real.negMulLog_mul _ _
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum,one_mul]
    rw [ha]
    have hh := mul_le_mul_of_nonneg_left h hw.le
    linarith only [hh]

/-- The binary-partition entropy bound and the exact subset cardinality
estimate used for the size of the narrow Bohr box. -/
theorem entropy_half_mass_cardinality {ι : Type} [DecidableEq ι]
    (A S : Finset ι) (p : ι→ℝ) (hSA : S⊆A)
    (hp : ∀ x∈A, 0≤p x) (hp1 : ∑ x∈A, p x=1)
    (hmass : (1:ℝ)/2≤∑ x∈S, p x) (d : ℝ)
    (hH : Real.log (A.card:ℝ)-2*d ≤ ∑ x∈A, Real.negMulLog (p x)) :
    (A.card:ℝ)*Real.exp (-4*d)/4 ≤ (S.card:ℝ) := by
  let V := SDiff.sdiff A S
  let w := ∑ x∈S, p x
  have hsne : S.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at hmass
    norm_num at hmass
  have hAne := hsne.mono hSA
  have hs0 : (0:ℝ)<S.card := Nat.cast_pos.mpr hsne.card_pos
  have hA0 : (0:ℝ)<A.card := Nat.cast_pos.mpr hAne.card_pos
  have hV : ∀ x∈V, 0≤p x := fun x hx => hp x (Finset.mem_sdiff.mp hx).1
  have hVsum : ∑ x∈V, p x=1-w := by
    have h := Finset.sum_sdiff (f := p) hSA
    rw [hp1] at h
    linarith only [h]
  have hwm : 0≤1-w := hVsum ▸ Finset.sum_nonneg hV
  have hSbd := entropy_le_mass_log_card S p (fun x hx => hp x (hSA hx))
  have hVbd := entropy_le_mass_log_card V p hV
  dsimp only at hSbd hVbd
  rw [hVsum] at hVbd
  have hvlog : (1-w)*Real.log (V.card:ℝ) ≤ (1-w)*Real.log (A.card:ℝ) := by
    by_cases hn : V.Nonempty
    · apply mul_le_mul_of_nonneg_left _ hwm
      exact Real.log_le_log (Nat.cast_pos.mpr hn.card_pos)
        (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := A) (t := S)))
    · rw [(Finset.not_nonempty_iff_eq_empty.mp hn),Finset.sum_empty] at hVsum
      rw [←hVsum,zero_mul,zero_mul]
  let b : Fin 2 → ℝ := fun i => if i=0 then w else 1-w
  have hb : ∀ i∈(Finset.univ : Finset (Fin 2)), 0≤b i := by
    intro i _
    dsimp [b]
    split_ifs
    · linarith only [hmass]
    · exact hwm
  have hb1 : ∑ i∈(Finset.univ : Finset (Fin 2)), b i=1 := by
    simp [Fin.sum_univ_two,b]
  have hbinary := entropy_le_log_card (Finset.univ : Finset (Fin 2)) (by simp) b hb hb1
  have hbin : Real.negMulLog w + Real.negMulLog (1-w) ≤ Real.log 2 := by
    simpa [Fin.sum_univ_two,b] using hbinary
  have hsplit := Finset.sum_sdiff (f := fun x => Real.negMulLog (p x)) hSA
  apply entropy_half_mass_subset_size (A.card:ℝ) (S.card:ℝ) _ d w hA0 hs0
    (by exact_mod_cast Finset.card_le_card hSA) hmass hH
  change (∑ x∈A, Real.negMulLog (p x))≤_
  linarith only [hsplit,hSbd,hVbd,hvlog,hbin]

end GoldbachWork

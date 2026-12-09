import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
namespace GoldbachWork
open scoped BigOperators

/-- Linear independence of the chosen generators modulo 2 lifts to every
power of 2 in an additive group where doubling is injective. -/
theorem divisibility_binary_lift {ι V : Type} [Fintype ι] [AddCommGroup V]
    (v : ι → V) (hinj : Function.Injective (fun x : V => (2:ℤ) • x))
    (hmod : ∀ (c : ι → ℤ) (w : V),
      (∑ i, c i • v i) = (2:ℤ) • w → ∀ i, (2:ℤ) ∣ c i)
    (k : ℕ) (c : ι → ℤ) (w : V)
    (heq : (∑ i, c i • v i) = (2:ℤ)^k • w) :
    ∀ i, (2:ℤ)^k ∣ c i := by
  classical
  induction k generalizing c w with
  | zero =>
      simp
  | succ k ih =>
      have he : (∑ i, c i • v i) = (2:ℤ) • ((2:ℤ)^k • w) := by
        rw [← mul_smul, mul_comm (2:ℤ), ← pow_succ]
        exact heq
      choose d hd using hmod c _ he
      have hcancel : (∑ i, d i • v i) = (2:ℤ)^k • w := by
        apply hinj
        change (2:ℤ) • (∑ i, d i • v i) = (2:ℤ) • ((2:ℤ)^k • w)
        rw [Finset.smul_sum]
        simpa only [hd, mul_smul] using he
      intro i
      obtain ⟨e, he'⟩ := ih d w hcancel i
      refine ⟨e, ?_⟩
      rw [hd i, he']
      ring

/-- Pack all base points and all independent-direction digit tuples into the
ambient group. The independence modulo 2 prevents carries from creating
collisions. -/
theorem binary_digit_embedding {ι B V : Type} [Fintype ι] [AddCommGroup V]
    (base : B → V) (hb : Function.Injective base)
    (v : ι → V) (hinj : Function.Injective (fun x : V => (2:ℤ) • x))
    (hmod : ∀ (c : ι → ℤ) (w : V),
      (∑ i, c i • v i) = (2:ℤ) • w → ∀ i, (2:ℤ) ∣ c i)
    (k : ℕ) :
    Function.Injective (fun p : B × (ι → Fin ((2:ℕ)^k)) =>
      (2:ℤ)^k • base p.1 + ∑ i, ((p.2 i).val : ℤ) • v i) := by
  classical
  intro p q hpq
  change (2:ℤ)^k • base p.1 + ∑ i, ((p.2 i).val : ℤ) • v i =
    (2:ℤ)^k • base q.1 + ∑ i, ((q.2 i).val : ℤ) • v i at hpq
  have hc : (∑ i, (((p.2 i).val : ℤ) - ((q.2 i).val : ℤ)) • v i) =
      (2:ℤ)^k • (base q.1 - base p.1) := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_sub]
    exact (sub_eq_sub_iff_add_eq_add).2 (by simpa only [add_comm] using hpq)
  have hpowNat : ((2:ℕ)^k : ℤ) = (2:ℤ)^k := by norm_cast
  have hdigits : p.2 = q.2 := by
    funext i
    apply Fin.ext
    have hd := divisibility_binary_lift v hinj hmod k _ _ hc i
    have hp : ((p.2 i).val : ℤ) < (2:ℤ)^k := by
      rw [← hpowNat]
      exact_mod_cast (p.2 i).isLt
    have hq : ((q.2 i).val : ℤ) < (2:ℤ)^k := by
      rw [← hpowNat]
      exact_mod_cast (q.2 i).isLt
    have hpn : (0:ℤ) ≤ (p.2 i).val := Int.natCast_nonneg _
    have hqn : (0:ℤ) ≤ (q.2 i).val := Int.natCast_nonneg _
    by_cases hle : ((q.2 i).val : ℤ) ≤ (p.2 i).val
    · have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (by omega : (0:ℤ) ≤ (p.2 i).val - (q.2 i).val)
        (by omega : ((p.2 i).val : ℤ) - (q.2 i).val < (2:ℤ)^k) hd
      omega
    · have hd' : ((2:ℤ)^k) ∣ ((q.2 i).val : ℤ) - (p.2 i).val := by
        simpa [neg_sub] using (dvd_neg.mpr hd)
      have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (by omega : (0:ℤ) ≤ (q.2 i).val - (p.2 i).val)
        (by omega : ((q.2 i).val : ℤ) - (p.2 i).val < (2:ℤ)^k) hd'
      omega
  have hpow (l : ℕ) : Function.Injective (fun x : V => (2:ℤ)^l • x) := by
    induction l with
    | zero => simpa only [pow_zero, one_smul] using (show Function.Injective (fun x : V => x) from fun _ _ h => h)
    | succ l ih =>
        simpa only [pow_succ, mul_smul, Function.comp_def] using ih.comp hinj
  have hpq' : (2:ℤ)^k • base p.1 = (2:ℤ)^k • base q.1 := by
    rw [hdigits] at hpq
    exact add_right_cancel hpq
  exact Prod.ext (hb (hpow k hpq')) hdigits

/-- The radix-lift step gives `g^r |B| ≤ |Wide|`, provided the packed
elements lie in the wide phase box and the projection is injective on it.
The analytic estimates must supply those two hypotheses. -/
theorem binary_packing_card {ι B Wide V : Type} [Fintype ι] [Fintype B] [Fintype Wide]
    [AddCommGroup V] (base : B → V) (hb : Function.Injective base)
    (v : ι → V) (hinj : Function.Injective (fun x : V => (2:ℤ) • x))
    (hmod : ∀ (c : ι → ℤ) (w : V),
      (∑ i, c i • v i) = (2:ℤ) • w → ∀ i, (2:ℤ) ∣ c i)
    (k : ℕ) (wide : Wide → V)
    (hcontain : ∀ (b : B) (d : ι → Fin ((2:ℕ)^k)),
      ∃ w, wide w = (2:ℤ)^k • base b + ∑ i, ((d i).val : ℤ) • v i) :
    Fintype.card B * ((2:ℕ)^k)^(Fintype.card ι) ≤ Fintype.card Wide := by
  classical
  choose lift hlift using hcontain
  have h := Fintype.card_le_of_injective (fun p : B × (ι → Fin ((2:ℕ)^k)) => lift p.1 p.2) (by
    intro p q hpq
    apply binary_digit_embedding base hb v hinj hmod k
    change (2:ℤ)^k • base p.1 + ∑ i, ((p.2 i).val : ℤ) • v i =
      (2:ℤ)^k • base q.1 + ∑ i, ((q.2 i).val : ℤ) • v i
    rw [← hlift p.1 p.2, ← hlift q.1 q.2]
    exact congrArg wide hpq)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h

end GoldbachWork

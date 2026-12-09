import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BinaryLift
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseBox
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.PhaseCongruence
namespace GoldbachWork
open scoped BigOperators

/-- Packing in a genuine lifted Bohr lattice: the mod-two divisibility
certificate and the narrow width force g^r independent translates into
the wide Bohr set. No arbitrary projection-injectivity hypothesis remains. -/
theorem bohr_rank_packing {Γ B : Type} [Fintype B]
    (ν : Γ → ℝ) (L : AddSubgroup (ℤ × (Γ → ℝ)))
    (hL : L ≤ phaseCongruence Γ ν)
    (base : B → L) (hb : Function.Injective base)
    {r : ℕ} (v : Fin r → L) (k : ℕ) (eps rho : ℝ) (hrho : rho<1/2)
    (hbase : ∀ b γ, |(base b).val.2 γ|≤eps)
    (hdir : ∀ i γ, |(v i).val.2 γ|≤eps)
    (hwidth : (((2:ℕ)^k):ℝ)*((r:ℝ)+1)*eps≤rho)
    (hinj : Function.Injective (fun x : L => (2:ℤ) • x))
    (hmod : ∀ (c : Fin r → ℤ) (w : L), (∑ i, c i • v i)=(2:ℤ) • w →
      ∀ i, (2:ℤ)∣c i)
    (W : Finset ℤ) (hW : ∀ x∈realBohr ν rho, x∈W) :
    Fintype.card B * ((2:ℕ)^k)^r ≤ W.card := by
  let D := Fin r → Fin ((2:ℕ)^k)
  let pack : B × D → L := fun p =>
    (2:ℤ)^k • base p.1 + ∑ i, ((p.2 i).val:ℤ) • v i
  have hpack : Function.Injective pack := binary_digit_embedding base hb v hinj hmod k
  let chi (γ : Γ) : L →+ ℝ := {
    toFun := fun x => x.val.2 γ
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have hbox (p : B × D) (γ : Γ) : |(pack p).val.2 γ|≤rho := by
    have hNatInt : (((2:ℕ)^k):ℤ)=(2:ℤ)^k := by norm_cast
    have h := phase_box_digit_bound (chi γ) (base p.1) v ((2:ℕ)^k) p.2 eps
      (hbase p.1 γ) (fun i => hdir i γ)
    change |(((2:ℤ)^k) • base p.1 + ∑ i, ((p.2 i).val:ℤ) • v i).val.2 γ|≤rho
    rw [← hNatInt]
    exact h.trans (by simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hwidth)
  let project : B × D → W := fun p =>
    ⟨(pack p).val.1, hW _ (cong_lift_projects_bohr ν rho (pack p).val
      (hL (pack p).property) (hbox p))⟩
  have hp : Function.Injective project := by
    intro p q hpq
    apply hpack
    apply Subtype.ext
    exact narrow_lift_proj_injective ν (pack p).val (pack q).val
      (hL (pack p).property) (hL (pack q).property)
      (fun γ => (hbox p γ).trans_lt hrho) (fun γ => (hbox q γ).trans_lt hrho)
      (congrArg Subtype.val hpq)
  have hc := Fintype.card_le_of_injective project hp
  simpa only [D,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hc

end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrRankPacking
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ModTwoRank
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ModTwoSpan
namespace GoldbachWork
open scoped BigOperators

/-- The exact linear rank test of the lifting argument. A small wide Bohr
set contradicts r available independent directions in the finite lattice
basis. The proof chooses the directions among the narrow generators. -/
theorem linear_bohr_rank_test {Γ B : Type} [Fintype B]
    (ν : Γ → ℝ) (L : AddSubgroup (ℤ × (Γ → ℝ)))
    (hL : L ≤ phaseCongruence Γ ν) (base : B → L) (hb : Function.Injective base)
    {s r k : ℕ} (e : L ≃ₗ[ℤ] (Fin s → ℤ))
    (hspan : Submodule.span ℤ (Set.range (e ∘ base))=⊤)
    (eps rho : ℝ) (hrho : rho<1/2)
    (hbase : ∀ b γ, |(base b).val.2 γ|≤eps)
    (hwidth : (((2:ℕ)^k):ℝ)*((r:ℝ)+1)*eps≤rho)
    (W : Finset ℤ) (hW : ∀ x∈realBohr ν rho, x∈W)
    (hsmall : W.card < Fintype.card B * ((2:ℕ)^k)^r) :
    s<r := by
  by_contra! hrs
  have hgspan : Submodule.span (ZMod 2) (Set.range (modTwoCoords ∘ (e ∘ base))) = ⊤ :=
    mod_two_span_of_int_span (e ∘ base) hspan
  obtain ⟨g,hg⟩ := select_mod_two_generators (e ∘ base)
    (by simpa only [Fintype.card_fin] using hrs) hgspan
  let v : Fin r → L := base ∘ g
  have hmod (c : Fin r → ℤ) (w : L) (h : (∑ i, c i • v i)=(2:ℤ) • w) :
      ∀ i, (2:ℤ)∣c i := by
    have heq := congrArg e h
    simp only [map_sum,map_zsmul] at heq
    exact mod_two_independent_divisibility (e ∘ v) hg c (e w) heq
  have hinj : Function.Injective (fun x : L => (2:ℤ) • x) := by
    intro x y h
    apply e.injective
    have heq := congrArg e h
    simp only [map_zsmul] at heq
    funext i
    have hi := congrFun heq i
    change (2:ℤ)*(e x i)=(2:ℤ)*(e y i) at hi
    omega
  have hc := bohr_rank_packing ν L hL base hb v k eps rho hrho hbase
    (fun i γ => hbase (g i) γ) hwidth hinj hmod W hW
  exact (not_lt_of_ge hc) hsmall

end GoldbachWork

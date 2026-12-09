import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrLatticeStructure
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrCover
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
namespace GoldbachWork
open scoped Pointwise

/-- The complete geometric covering step, once a dense subset lies in
small phases and the wide box has the required cardinality bound. -/
theorem finite_bohr_convex_cover {Γ : Type}
    (ν : Γ → ℝ) (A S W : Finset ℤ) (K : ℝ)
    (hne : S.Nonempty) (hSA : S⊆A)
    (hAA : ((A+A).card:ℝ) ≤ K*(A.card:ℝ))
    (eps rho : ℝ) (r k : ℕ) (heps : eps≤rho) (hrho : rho<1/2)
    (hwidth : (((2:ℕ)^k):ℝ)*((r:ℝ)+1)*eps≤rho)
    (hS : ∀ x∈S-S, x∈realBohr ν eps)
    (hW : ∀ x∈realBohr ν rho, x∈W)
    (hsmall : W.card<S.card*((2:ℕ)^k)^r) :
    ∃ (Q F : Finset ℤ), Q.card≤W.card ∧ A⊆F+Q ∧
      (F.card:ℝ) ≤ K*(A.card:ℝ)/(S.card:ℝ) ∧
      ∃ s<r, ∃ C : Set (Fin s → ℝ), ∃ φ : (Fin s → ℤ) →+ ℤ,
        C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ (∀ x∈C, -x∈C) ∧
        (∀ q∈Q, ∃ x : Fin s → ℤ, (fun i => (x i:ℝ))∈C ∧ φ x=q) ∧
        (∀ x : Fin s → ℤ, (fun i => (x i:ℝ))∈C → φ x∈Q) := by
  classical
  let Q := W.filter (fun x => x∈realBohr ν eps)
  have hQ (x : ℤ) : x∈Q ↔ x∈realBohr ν eps := by
    constructor
    · exact fun hx => (Finset.mem_filter.mp hx).2
    · intro hx
      refine Finset.mem_filter.mpr ⟨hW x ?_,hx⟩
      intro γ
      obtain ⟨z,hz⟩ := hx γ
      exact ⟨z,hz.trans heps⟩
  have hSQ : S-S⊆Q := fun x hx => (hQ x).2 (hS x hx)
  have hhne := hne
  obtain ⟨x,hx⟩ := hhne
  let T := S.image (fun y => y-x)
  have hT : T⊆Q := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hSQ (Finset.mem_sub.mpr ⟨y,hy,x,hx,rfl⟩)
  have hsQ : S.card≤Q.card := by
    have hTd : T.card=S.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)
    exact hTd ▸ Finset.card_le_card hT
  have hneQ : Q.Nonempty := Finset.card_pos.mp (hne.card_pos.trans_le hsQ)
  obtain ⟨F,_,hF,hcover⟩ := cover_from_large_subset A S Q K hne hSA hAA hSQ
  refine ⟨Q,F,Finset.card_le_card (Finset.filter_subset _ _),hcover,hF,?_⟩
  exact narrow_bohr_lattice_structure ν Q W hneQ eps rho r k hrho hwidth hQ hW
    (hsmall.trans_le (Nat.mul_le_mul_right _ hsQ))

end GoldbachWork

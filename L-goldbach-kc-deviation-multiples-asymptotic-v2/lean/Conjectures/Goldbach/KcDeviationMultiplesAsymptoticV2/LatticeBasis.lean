import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace GoldbachWork

/-- A finite family of lifted points spans a free lattice, and the same
family spans all integer coordinates in a finite lattice basis. -/
theorem finite_family_lattice_basis {A M : Type} [Finite A] [AddCommGroup M]
    [Module.IsTorsionFree ℤ M] (u : A → M) :
    let L := Submodule.span ℤ (Set.range u)
    let gen : A → L := fun a => ⟨u a, Submodule.subset_span (Set.mem_range_self a)⟩
    ∃ (r : ℕ) (e : L ≃ₗ[ℤ] (Fin r → ℤ)),
      Submodule.span ℤ (Set.range (e ∘ gen))=⊤ := by
  intro L gen
  classical
  haveI : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range u)
  haveI : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let e := (Module.finBasis ℤ L).equivFun
  have hgen : Submodule.span ℤ (Set.range gen)=⊤ := by
    apply Submodule.map_injective_of_injective L.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      ← Set.range_comp]
    change Submodule.span ℤ (Set.range u)=L
    rfl
  refine ⟨_,e,?_⟩
  rw [Set.range_comp]
  change Submodule.span ℤ (e.toLinearMap '' Set.range gen) = ⊤
  rw [← Submodule.map_span e.toLinearMap, hgen, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

end GoldbachWork

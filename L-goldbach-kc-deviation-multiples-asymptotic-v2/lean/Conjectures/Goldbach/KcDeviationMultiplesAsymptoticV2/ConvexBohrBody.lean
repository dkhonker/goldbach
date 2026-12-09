import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
namespace GoldbachWork
open scoped Pointwise

/-- Exact convex-body realization of a finite narrow Bohr set in already
chosen lattice coordinates. The spectrum can have infinitely many phases. -/
theorem narrow_box_convex_body {ι Γ : Type} [Fintype ι] (Q : Finset ℤ)
    (hq : Q.Nonempty) (lift : Q → ι → ℤ) (φ : (ι → ℤ) →+ ℤ)
    (χ : Γ → (ι → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ)
    (hφ : ∀ q : Q, φ (lift q)=q.val)
    (hgood : ∀ (q : Q) (γ : Γ), |χ γ (fun i => (lift q i:ℝ))| ≤ ε)
    (hvalid : ∀ x : ι → ℤ, (∀ γ : Γ, |χ γ (fun i => (x i:ℝ))| ≤ ε) → φ x ∈ Q) :
    ∃ C : Set (ι → ℝ), C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ x∈C, -x∈C) ∧
      (∀ q∈Q, ∃ x : ι → ℤ, (fun i => (x i:ℝ))∈C ∧ φ x=q) ∧
      (∀ x : ι → ℤ, (fun i => (x i:ℝ))∈C → φ x∈Q) := by
  classical
  let R : Set (ι → ℝ) := Set.range (fun q : Q => fun i => (lift q i:ℝ))
  let S := R ∪ -R
  let C := convexHull ℝ S
  have hRf : R.Finite := Set.finite_range _
  have hnRf : (-R).Finite := by rw [← Set.image_neg_eq_neg]; exact hRf.image _
  have hfin : S.Finite := hRf.union hnRf
  have hR : R ⊆ C := Set.subset_union_left.trans (subset_convexHull ℝ S)
  have hne : C.Nonempty := by
    obtain ⟨q,hq'⟩ := hq
    exact ⟨_, hR ⟨⟨q,hq'⟩,rfl⟩⟩
  have hneg : -S = S := by
    ext x
    simp only [S, Set.mem_neg, Set.mem_union, neg_neg, or_comm]
  have hsym : ∀ x∈C, -x∈C := by
    intro x hx
    have he : -C=C := by dsimp [C]; rw [← convexHull_neg, hneg]
    rw [← he]
    exact Set.neg_mem_neg.mpr hx
  have hbounds (x : ι → ℝ) (hx : x∈C) (γ : Γ) : |χ γ x|≤ε := by
    let box : Set (ι → ℝ) := (χ γ) ⁻¹' Set.Icc (-ε) ε
    have hbox : Convex ℝ box := (convex_Icc _ _).linear_preimage _
    have hsbox : S ⊆ box := by
      intro y hy
      change χ γ y ∈ Set.Icc (-ε) ε
      rcases hy with hy|hy
      · obtain ⟨q,rfl⟩ := hy
        exact abs_le.mp (hgood q γ)
      · have hny : -y∈R := Set.mem_neg.mp hy
        obtain ⟨q,hqy⟩ := hny
        have hqy' := congrArg (χ γ) hqy
        rw [map_neg] at hqy'
        have ha := hgood q γ
        rw [hqy',abs_neg] at ha
        exact abs_le.mp ha
    exact abs_le.mpr (convexHull_min hsbox hbox hx)
  refine ⟨C,hne,hfin.isCompact_convexHull ℝ,convex_convexHull ℝ S,hsym,?_,?_⟩
  · intro q hq'
    refine ⟨lift ⟨q,hq'⟩, hR ?_, hφ ⟨q,hq'⟩⟩
    exact ⟨⟨q,hq'⟩,rfl⟩
  · intro x hx
    exact hvalid x (hbounds _ hx)

end GoldbachWork

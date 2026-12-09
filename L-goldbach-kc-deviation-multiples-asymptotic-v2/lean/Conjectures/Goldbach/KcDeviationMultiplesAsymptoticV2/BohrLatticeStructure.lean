import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LinearBohrRank
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ConvexBohrBody
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LatticeBasis
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LatticePhaseExtension
import Mathlib.Algebra.Module.Torsion.Basic
namespace GoldbachWork

/-- Exact geometric half of Lemma 15. Given narrow and wide Fourier Bohr
sets and their cardinal separation, the narrow set is a symmetric convex
lattice progression of rank below r.  No Freiman bound is assumed. -/
theorem narrow_bohr_lattice_structure {Γ : Type}
    (ν : Γ → ℝ) (Q W : Finset ℤ) (hne : Q.Nonempty) (eps rho : ℝ)
    (r k : ℕ) (hrho : rho<1/2)
    (hwidth : (((2:ℕ)^k):ℝ)*((r:ℝ)+1)*eps≤rho)
    (hQ : ∀ x, x∈Q ↔ x∈realBohr ν eps)
    (hW : ∀ x∈realBohr ν rho, x∈W)
    (hsmall : W.card<Q.card*((2:ℕ)^k)^r) :
    ∃ s<r, ∃ C : Set (Fin s → ℝ), ∃ φ : (Fin s → ℤ) →+ ℤ,
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ (∀ x∈C, -x∈C) ∧
      (∀ q∈Q, ∃ x : Fin s → ℤ, (fun i => (x i:ℝ))∈C ∧ φ x=q) ∧
      (∀ x : Fin s → ℤ, (fun i => (x i:ℝ))∈C → φ x∈Q) := by
  classical
  have hlift (q : Q) := real_bohr_has_lift ν eps q.val ((hQ q.val).mp q.property)
  choose u huc hup huph using hlift
  let L := Submodule.span ℤ (Set.range u)
  let gen : Q → L := fun q => ⟨u q, Submodule.subset_span (Set.mem_range_self q)⟩
  obtain ⟨s,e,hspan⟩ := finite_family_lattice_basis u
  have hL : L.toAddSubgroup ≤ phaseCongruence Γ ν := by
    intro p hp
    change p∈L at hp
    refine Submodule.span_induction (p := fun z _ => z∈phaseCongruence Γ ν)
      ?_ (AddSubgroup.zero_mem _) ?_ ?_ hp
    · rintro _ ⟨q,rfl⟩
      exact huc q
    · intro x y _ _ hx hy
      exact AddSubgroup.add_mem _ hx hy
    · intro a x _ hx
      exact AddSubgroup.zsmul_mem _ hx a
  have hgen : Function.Injective gen := by
    intro p q hpq
    apply Subtype.ext
    have h := congrArg (fun x : L => x.val.1) hpq
    exact (hup p).symm.trans (h.trans (hup q))
  have hs : s<r := linear_bohr_rank_test ν L.toAddSubgroup hL gen hgen e hspan
    eps rho hrho huph hwidth W hW (by simpa only [Fintype.card_coe] using hsmall)
  let proj : L →+ ℤ := {
    toFun := fun p => p.val.1
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let phase (γ : Γ) : L →+ ℝ := {
    toFun := fun p => p.val.2 γ
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let φ := proj.comp e.symm.toLinearMap.toAddMonoidHom
  let χ := fun γ => extend_integer_phase ((phase γ).comp e.symm.toLinearMap.toAddMonoidHom)
  have hχ (x : Fin s → ℤ) (γ : Γ) :
      χ γ (fun i => (x i:ℝ)) = (e.symm x).val.2 γ :=
    extend_integer_phase_agrees _ _
  have hφ (q : Q) : φ (e (gen q))=q.val := by
    change (e.symm (e (gen q))).val.1=q.val
    rw [LinearEquiv.symm_apply_apply]
    exact hup q
  have hgood (q : Q) (γ : Γ) : |χ γ (fun i => (e (gen q) i:ℝ))|≤eps := by
    rw [hχ,LinearEquiv.symm_apply_apply]
    exact huph q γ
  have hvalid (x : Fin s → ℤ) (hx : ∀ γ, |χ γ (fun i => (x i:ℝ))|≤eps) : φ x∈Q := by
    apply (hQ (φ x)).2
    exact cong_lift_projects_bohr ν eps (e.symm x).val (hL (e.symm x).property)
      (fun γ => (hχ x γ) ▸ hx γ)
  obtain ⟨C,hC⟩ := narrow_box_convex_body Q hne (e ∘ gen) φ χ eps hφ hgood hvalid
  exact ⟨s,hs,C,φ,hC⟩

end GoldbachWork

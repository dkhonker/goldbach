import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.NatInt
namespace GoldbachWork

/-- Integer generators of the full lattice also span its mod-two reduction.
No selected set of directions is assumed at this stage. -/
theorem mod_two_span_of_int_span {ι A : Type} (v : A → ι → ℤ)
    (hv : Submodule.span ℤ (Set.range v)=⊤) :
    Submodule.span (ZMod 2) (Set.range (fun a i => (v a i : ZMod 2)))=⊤ := by
  let red : (ι → ℤ) → (ι → ZMod 2) := fun w i => (w i : ZMod 2)
  let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) (Set.range (red ∘ v))
  have hredAdd (x y : ι → ℤ) : red (x+y)=red x+red y := by
    funext i; exact Int.cast_add _ _
  have hredSmul (a : ℤ) (x : ι → ℤ) : red (a • x)=(a:ZMod 2) • red x := by
    funext i
    simp [red, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
  have hredZero : red (0 : ι → ℤ)=0 := by
    funext i; exact Int.cast_zero
  have hin (x : ι → ℤ) (hx : x∈Submodule.span ℤ (Set.range v)) : red x∈S := by
    refine Submodule.span_induction (p := fun z _ => red z ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨a,rfl⟩
    · rw [hredZero]
      exact S.zero_mem
    · intro x y _ _ h₁ h₂
      rw [hredAdd]
      exact S.add_mem h₁ h₂
    · intro a x _ hx'
      rw [hredSmul]
      exact S.smul_mem _ hx'
  change S=⊤
  apply top_unique
  intro y _
  let x : ι → ℤ := fun i => (y i).val
  have hx : x∈Submodule.span ℤ (Set.range v) := by rw [hv]; trivial
  have he : red x=y := by
    funext i
    exact (Int.cast_natCast (R := ZMod 2) ((y i).val)).trans (ZMod.natCast_zmod_val _)
  rw [← he]
  exact hin x hx

end GoldbachWork

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
namespace GoldbachWork
open scoped BigOperators

/-- Reduce the coordinates of a lattice vector modulo two.  The basis
identifies the free lattice with an integer-valued function type. -/
def modTwoCoords {ι : Type} (x : ι → ℤ) : ι → ZMod 2 :=
  fun i => (x i : ZMod 2)

/-- A spanning family modulo two contains as many independent members
as the integer rank permits. The chosen indices are actual generators. -/
theorem select_mod_two_generators {ι A : Type} [Fintype ι]
    (v : A → ι → ℤ) {r : ℕ} (hr : r≤Fintype.card ι)
    (hspan : Submodule.span (ZMod 2) (Set.range (modTwoCoords ∘ v)) = ⊤) :
    ∃ g : Fin r → A, LinearIndependent (ZMod 2) (fun i => modTwoCoords (v (g i))) := by
  classical
  let s : Set (ι → ZMod 2) := Set.range (modTwoCoords ∘ v)
  have ht : Submodule.span (ZMod 2) s = ⊤ := hspan
  have hc : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) = Fintype.card ι := by
    rw [ht, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨w, hw, _, hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) s
  let e : Fin r → Fin (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s)) :=
    fun i => ⟨i.val, i.isLt.trans_le (hc.symm ▸ hr)⟩
  have he : Function.Injective e := by
    intro i j eq
    have heq : (e i).val = (e j).val := congrArg Fin.val eq
    exact Fin.ext heq
  have hrepr (i : Fin r) : ∃ a : A, modTwoCoords (v a) = w (e i) := hw (e i)
  choose g hg using hrepr
  refine ⟨g,?_⟩
  simpa only [hg, Function.comp_def] using hLI.comp e he

/-- A mod-two independent family satisfies the exact divisibility
hypothesis of the already checked binary packing argument. -/
theorem mod_two_independent_divisibility {ι κ : Type} [Fintype κ]
    (v : κ → ι → ℤ)
    (hv : LinearIndependent (ZMod 2) (fun i => modTwoCoords (v i)))
    (c : κ → ℤ) (w : ι → ℤ)
    (h : (∑ i, c i • v i) = (2:ℤ) • w) :
    ∀ i, (2:ℤ) ∣ c i := by
  classical
  have hsum : (∑ i, (c i:ZMod 2) • modTwoCoords (v i)) = 0 := by
    funext j
    have hj := congrFun h j
    rw [Finset.sum_apply] at hj
    simp only [Pi.smul_apply, zsmul_eq_mul] at hj
    have hz2 : ((2:ℤ):ZMod 2)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 (dvd_refl _)
    have hh := congrArg (fun z : ℤ => (z:ZMod 2)) hj
    change ((∑ i, c i * v i j : ℤ):ZMod 2) = ((2*w j:ℤ):ZMod 2) at hh
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, modTwoCoords, Pi.zero_apply,
      Int.cast_sum, Int.cast_mul, hz2, zero_mul] using hh
  intro i
  have hz := (Fintype.linearIndependent_iff.mp hv) (fun i => (c i:ZMod 2)) hsum i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

end GoldbachWork

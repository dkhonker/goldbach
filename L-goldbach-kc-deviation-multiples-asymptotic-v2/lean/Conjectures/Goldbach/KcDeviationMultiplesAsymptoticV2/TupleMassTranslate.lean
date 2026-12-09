import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TupleMoments
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
namespace GoldbachWork
open scoped BigOperators Pointwise

/-- The mass of any window under a uniform convolution power cannot
exceed the density of B in some translate of that window. -/
theorem tuple_mass_forces_translate (B W : Finset ℤ) (hB : B.Nonempty) (hW : W.Nonempty)
    (j : ℕ) (hj : 1≤j) :
    ∃ a : ℤ, (B.card:ℝ) *
      (∑ x∈(KcFifthLog.tupleSupport B j).filter (fun x => x∈W), KcFifthLog.tupleWeight B j x) ≤
      ((B.filter (fun x => x-a∈W)).card:ℝ) := by
  classical
  let A := B-W
  let F (a : ℤ) := (B.filter (fun x => x-a∈W)).card
  have hA : A.Nonempty := hB.sub hW
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image A F hA
  have hglob (x : ℤ) : (F x:ℝ)≤F a := by
    by_cases hx : x∈A
    · exact_mod_cast hmax x hx
    · have h0 : B.filter (fun y => y-x∈W)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hb,hw⟩ := Finset.mem_filter.mp hy
        exact hx (Finset.mem_sub.mpr ⟨y,hb,y-x,hw,by omega⟩)
      simp [F,h0]
  have h := KcFifthLog.tupleWeight_local_bound (B := B) (P := W) hB hj hglob 0
  have hbpos : (0:ℝ)<B.card := Nat.cast_pos.mpr hB.card_pos
  refine ⟨a,?_⟩
  have hh := (le_div_iff₀ hbpos).mp h
  simpa only [sub_zero,mul_comm] using hh

end GoldbachWork

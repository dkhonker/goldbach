import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
namespace GoldbachWork
open scoped BigOperators

noncomputable def tableEntropy {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- Pushforward of the independent product law through the difference map.
The type κ can be the finite set of differences of a fixed support. -/
noncomputable def pairPush {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (diff : ι → ι → κ) (p q : ι → ℝ) (z : κ) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (ι × ι)).filter (fun ij => diff ij.1 ij.2 = z),
    p ij.1 * q ij.2

noncomputable def tableDistance {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (diff : ι → ι → κ) (p q : ι → ℝ) : ℝ :=
  tableEntropy (pairPush diff p q) - (tableEntropy p + tableEntropy q)/2

/-- Continuity of finite entropy in the list of input masses, even at a
zero coordinate. -/
theorem continuous_tableEntropy {ι : Type} [Fintype ι] :
    Continuous (tableEntropy (ι := ι)) :=
  continuous_finsetSum _ (fun i _ => Real.continuous_negMulLog.comp (continuous_apply i))

private theorem continuous_pairPush {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (diff : ι → ι → κ) (z : κ) :
    Continuous (fun pq : (ι → ℝ) × (ι → ℝ) => pairPush diff pq.1 pq.2 z) := by
  unfold pairPush
  apply continuous_finsetSum
  intro ij _
  exact ((continuous_apply ij.1).comp continuous_fst).mul
    ((continuous_apply ij.2).comp continuous_snd)

theorem continuous_tableDistance {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (diff : ι → ι → κ) :
    Continuous (fun pq : (ι → ℝ) × (ι → ℝ) => tableDistance diff pq.1 pq.2) := by
  unfold tableDistance
  have hpush : Continuous (fun pq : (ι → ℝ) × (ι → ℝ) => pairPush diff pq.1 pq.2) :=
    continuous_pi (continuous_pairPush diff)
  have h1 := (continuous_tableEntropy (ι := κ)).comp hpush
  have h2 := (continuous_tableEntropy (ι := ι)).comp
    (continuous_fst : Continuous (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)))
  have h3 := (continuous_tableEntropy (ι := ι)).comp
    (continuous_snd : Continuous (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)))
  exact h1.sub ((h2.add h3).div_const 2)

noncomputable def entropicObjective {V : Type} (d : V × V → ℝ) (u : V)
    (lam : ℝ) (pq : V × V) : ℝ :=
  d pq + lam * (d (pq.1,u) + d (pq.2,u))

/-- The compact variational step is independent of the special form of the
distance; its application below has no unknown optimality hypothesis. -/
theorem compact_penalized_minimizer {V : Type} [TopologicalSpace V]
    (S : Set V) (hS : IsCompact S) (u : V) (hu : u∈S)
    (d : V × V → ℝ) (hd : Continuous d) (lam : ℝ) :
    ∃ pq ∈ S ×ˢ S, IsMinOn (entropicObjective d u lam) (S ×ˢ S) pq := by
  have h1 : Continuous (fun pq : V × V => (pq.1,u)) :=
    continuous_fst.prodMk continuous_const
  have h2 : Continuous (fun pq : V × V => (pq.2,u)) :=
    continuous_snd.prodMk continuous_const
  have hf : Continuous (entropicObjective d u lam) :=
    hd.add (continuous_const.mul ((hd.comp h1).add (hd.comp h2)))
  exact (hS.prod hS).exists_isMinOn ⟨(u,u),hu,hu⟩ hf.continuousOn

/-- Existence of the minimizing pair for finite probability simplices. -/
theorem entropy_penalty_minimizer {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (diff : ι → ι → κ) (u : ι → ℝ) (hu : u ∈ stdSimplex ℝ ι) (lam : ℝ) :
    ∃ pq ∈ (stdSimplex ℝ ι) ×ˢ (stdSimplex ℝ ι),
      IsMinOn (entropicObjective (fun pq => tableDistance diff pq.1 pq.2) u lam)
        ((stdSimplex ℝ ι) ×ˢ (stdSimplex ℝ ι)) pq :=
  compact_penalized_minimizer _ (isCompact_stdSimplex ℝ ι) u hu _
    (continuous_tableDistance diff) lam

end GoldbachWork

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/- Port of the finite weighted-inverse portion of
Conjectures/Goldbach/KcDeviationExceptionFifthLog/Combinatorics.lean in the pinned
public Goldbach-Proofs repository. No use of the unverified Model module.
The underlying BSG formalization is also present in the verified
Conjectures.Goldbach.DyadicExceptionLittleOSqrt module.
-/

-- Extracted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt.
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
The finite Balog–Szemerédi–Gowers argument below is from roos-j/lean-trilinearht,
TrilinearHT/Auto/Prerequisites/BalogSzemerediGowers.lean,
revision 7b4209609e6a7fb9d9935973ee8541495f943660. It uses Mathlib only.
-/
namespace KcFifthBsg
open scoped BigOperators Pointwise NNReal

/-- Neighborhood in the first part of a finite bipartite relation. -/
noncomputable def bipartiteNeighborhood {α β : Type*} [Fintype α]
    (E : α → β → Prop) (b : β) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => E a b)

/-- The ordinary counting cardinality of the bipartite edge set. -/
noncomputable def bipartiteEdgeCount {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset (α × β)).filter (fun p => E p.1 p.2)).card

/-- The number of common neighbors of an ordered pair of first-part vertices. -/
noncomputable def bipartiteCodegree {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : ℕ := by
  classical
  exact ((Finset.univ : Finset β).filter (fun b => E a b ∧ E a' b)).card

theorem bipartiteCodegree_symm {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : bipartiteCodegree E a a' = bipartiteCodegree E a' a := by
  classical
  unfold bipartiteCodegree
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- Counting edges by their second-part endpoint gives the neighborhood first moment. -/
theorem bipartite_sum_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    ∑ b, (bipartiteNeighborhood E b).card = bipartiteEdgeCount E := by
  classical
  simp only [bipartiteNeighborhood, bipartiteEdgeCount, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Finite Cauchy-Schwarz gives the lower second moment used by dependent random choice. -/
theorem bipartite_edge_sq_le_neighborhood_sq {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    (bipartiteEdgeCount E : ℝ) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun _ => (1 : ℝ)) (fun b => ((bipartiteNeighborhood E b).card : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, bipartite_sum_neighborhood_card] using h

/-- Source second moment without division, valid also when the part-size bound is zero. -/
theorem bipartite_second_moment_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 ≤ η)
    (hβ : Fintype.card β ≤ n) (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    η ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) *
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  have h := bipartite_edge_sq_le_neighborhood_sq E
  have hsq := pow_le_pow_left₀ (mul_nonneg hη (sq_nonneg _)) hedges 2
  have hc : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  calc
    _ = (η * (n : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (bipartiteEdgeCount E : ℝ) ^ 2 := hsq
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _)))

/-! ### Bad-pair averaging -/

/-- Ordered pairs in a finite set whose common-neighbor count is below a threshold. -/
noncomputable def bipartiteBadPairs {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset (α × α) := by
  classical
  exact (Y ×ˢ Y).filter (fun p => (bipartiteCodegree E p.1 p.2 : ℝ) < τ)

/-- Bad partners of a specified vertex, with ordered-pair convention. -/
noncomputable def bipartiteBadPartners {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) : Finset α := by
  classical
  exact Y.filter (fun a' => (bipartiteCodegree E a a' : ℝ) < τ)

theorem bipartiteBadPairs_card_eq_sum {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) :
    (bipartiteBadPairs E τ Y).card = ∑ a ∈ Y, (bipartiteBadPartners E τ Y a).card := by
  classical
  simp only [bipartiteBadPairs, bipartiteBadPartners, Finset.card_filter, Finset.sum_product]

open scoped Classical in
theorem bipartiteBadPairs_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (b : β) :
    (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        (if E a b ∧ E a' b then 1 else 0) else 0 := by
  classical
  simp only [bipartiteBadPairs, bipartiteNeighborhood, Finset.card_filter,
    Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : E a b
  · simp only [ha, ite_true, true_and]
    apply Finset.sum_congr rfl
    intro a' _
    by_cases ha' : E a' b <;>
      by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ <;> simp [ha', hbad]
  · simp [ha]

/-- A bad ordered pair belongs to exactly its codegree many neighborhoods. -/
theorem bipartite_bad_pairs_double_count {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) :
    ∑ b, (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 := by
  classical
  simp_rw [bipartiteBadPairs_neighborhood_card]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ
  · simp only [hbad, ite_true]
    simp only [bipartiteCodegree, Finset.card_filter]
  · simp [hbad]

/-- The total bad-pair count is at most the codegree threshold times the
number of ordered pairs in the first part. -/
theorem bipartite_bad_pairs_sum_le {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ b, ((bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ 2 * τ := by
  classical
  calc
    _ = ∑ a, ∑ a', ((if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 : ℕ) : ℝ) := by
      exact_mod_cast bipartite_bad_pairs_double_count E τ
    _ ≤ ∑ _a : α, ∑ _a' : α, τ := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro a' _
      split_ifs with hbad
      · exact hbad.le
      · simpa only [Nat.cast_zero] using hτ
    _ = _ := by simp; ring

/-- Blueprint `lem:four-paths`, lines 670-674: select an actual neighborhood
whose squared size minus one hundred times its bad ordered pairs is at least
half the density-squared scale. The zero-size case is handled separately by
the final graph theorem, so the sampling step has a positive size bound. -/
theorem bipartite_dense_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η ^ 2 * (n : ℝ) ^ 2 / 2 ≤
      ((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := bipartite_second_moment_lower E hη.le hβ hedges
  have hmoment : η ^ 2 * (n : ℝ) ^ 3 ≤
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hm]
  have hbad := bipartite_bad_pairs_sum_le E
    (τ := η ^ 2 * n / 100000) (by positivity)
  have hαr : (Fintype.card α : ℝ) ≤ n := by exact_mod_cast hα
  have hβr : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  have hbad' : ∑ b, ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 3 / 100000 := by
    apply hbad.trans
    calc
      _ ≤ (n : ℝ) ^ 2 * (η ^ 2 * n / 100000) := by gcongr
      _ = _ := by ring
  have hepos : 0 < bipartiteEdgeCount E := by
    have h : (0 : ℝ) < bipartiteEdgeCount E :=
      (mul_pos hη (sq_pos_of_pos hnr)).trans_le hedges
    exact_mod_cast h
  have hnonempty : (Finset.univ : Finset β).Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero
      (f := fun b => (bipartiteNeighborhood E b).card)
    rw [bipartite_sum_neighborhood_card]
    exact hepos.ne'
  have hsum : (Fintype.card β : ℝ) * (η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hβr (by positivity)).trans
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith only [mul_nonneg (sq_nonneg η) (pow_nonneg hnr.le 3), hnr, hm, hbad']
  have hs : (∑ _b : β, η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by simpa using hsum
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le hnonempty hs
  exact ⟨b, hb⟩

/-! ### Deleting vertices with many bad partners -/

/-- Retain exactly the vertices with at most one quarter of the neighborhood
as bad partners, as in the source deletion step. -/
noncomputable def bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset α := by
  classical
  exact Y.filter (fun a => ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4)

theorem mem_bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) :
    a ∈ bipartiteRetained E τ Y ↔ a ∈ Y ∧
      ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4 := by
  classical
  simp [bipartiteRetained]

theorem bipartiteRetained_subset {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : bipartiteRetained E τ Y ⊆ Y := by
  intro a ha
  exact ((mem_bipartiteRetained E τ Y a).mp ha).1

open Classical in
/-- Source deletion count: fewer than `|Y|/25` vertices are deleted when
fewer than `|Y|^2/100` ordered pairs are bad. -/
theorem bipartite_deleted_card_lt {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    ((Y \ bipartiteRetained E τ Y).card : ℝ) < (Y.card : ℝ) / 25 := by
  classical
  have hY : (0 : ℝ) < Y.card := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) Y.card,
      Nat.cast_nonneg (α := ℝ) (bipartiteBadPairs E τ Y).card, hbad]
  have hd : ((Y \ bipartiteRetained E τ Y).card : ℝ) * (Y.card : ℝ) / 4 ≤
      ((bipartiteBadPairs E τ Y).card : ℝ) := by
    calc
      _ = ∑ _a ∈ Y \ bipartiteRetained E τ Y, (Y.card : ℝ) / 4 := by simp; ring
      _ ≤ ∑ a ∈ Y \ bipartiteRetained E τ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨haY, haN⟩
        exact (lt_of_not_ge (fun h => haN ((mem_bipartiteRetained E τ Y a).mpr
          ⟨haY, h⟩))).le
      _ ≤ ∑ a ∈ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast (bipartiteBadPairs_card_eq_sum E τ Y).symm
  apply (mul_lt_mul_iff_right₀ hY).mp
  nlinarith only [hd, hbad]

/-- At least twenty-four twenty-fifths of the neighborhood remains. -/
theorem bipartiteRetained_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    24 * (Y.card : ℝ) / 25 < (bipartiteRetained E τ Y).card := by
  classical
  have hd := bipartite_deleted_card_lt E τ Y hbad
  have he : ((Y \ bipartiteRetained E τ Y).card : ℝ) +
      (bipartiteRetained E τ Y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bipartiteRetained_subset E τ Y)
  linarith only [hd, he]

/-- Blueprint `lem:four-paths`, line 675: the selected neighborhood is large,
and the actual retained set has size at least `eta*n/4`. Every retained vertex
has at most a quarter of the original neighborhood as bad partners. -/
theorem bipartite_dense_retained_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) ∧
      η * n / 4 ≤ ((bipartiteRetained E (η ^ 2 * n / 100000)
        (bipartiteNeighborhood E b)).card : ℝ) ∧
      ∀ a ∈ bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b),
        ((bipartiteBadPartners E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b) a).card : ℝ) ≤ (bipartiteNeighborhood E b).card / 4 := by
  obtain ⟨b, hb⟩ := bipartite_dense_neighborhood E hn hη hα hβ hedges
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hbad0 := Nat.cast_nonneg (α := ℝ)
    (bipartiteBadPairs E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b)).card
  have hY : η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    nlinarith only [sq_nonneg (η * (n : ℝ)), hb]
  have hbad : 100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) < ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    have hp : 0 < η ^ 2 * (n : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hret := bipartiteRetained_card_lower E (η ^ 2 * n / 100000)
    (bipartiteNeighborhood E b) hbad
  refine ⟨b, hY, ?_, ?_⟩
  · have hx : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le hnr.le
    linarith
  · intro a ha
    exact ((mem_bipartiteRetained E _ _ a).mp ha).2

/-! ### Common middle vertices and four-step paths -/

/-- The common good partners of two retained endpoints inside the original neighborhood. -/
noncomputable def bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y : α) : Finset α := by
  classical
  exact Y \ (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y)

theorem mem_bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y u : α) :
    u ∈ bipartiteCommonGood E τ Y x y ↔ u ∈ Y ∧
      τ ≤ (bipartiteCodegree E x u : ℝ) ∧ τ ≤ (bipartiteCodegree E y u : ℝ) := by
  classical
  simp only [bipartiteCommonGood, bipartiteBadPartners, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hbad⟩
    exact ⟨hu, le_of_not_gt (fun h => hbad (Or.inl ⟨hu, h⟩)),
      le_of_not_gt (fun h => hbad (Or.inr ⟨hu, h⟩))⟩
  · rintro ⟨hu, hx, hy⟩
    exact ⟨hu, fun h => h.elim (fun h => (not_lt_of_ge hx) h.2)
      (fun h => (not_lt_of_ge hy) h.2)⟩

/-- At least half the original neighborhood is a good partner of both retained endpoints. -/
theorem bipartiteCommonGood_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 ≤ (bipartiteCommonGood E τ Y x y).card := by
  classical
  have hsub : bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y ⊆ Y := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu <;>
      exact (Finset.mem_filter.mp hu).1
  have he : ((bipartiteCommonGood E τ Y x y).card : ℝ) +
      (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hc : ((bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card : ℝ) ≤
      (bipartiteBadPartners E τ Y x).card + (bipartiteBadPartners E τ Y y).card := by
    exact_mod_cast Finset.card_union_le (bipartiteBadPartners E τ Y x)
      (bipartiteBadPartners E τ Y y)
  have hxb := ((mem_bipartiteRetained E τ Y x).mp hx).2
  have hyb := ((mem_bipartiteRetained E τ Y y).mp hy).2
  linarith only [he, hc, hxb, hyb]

/-- Actual four-step paths with fixed endpoints. The three interior vertices
are freely chosen; repeated vertices are permitted. -/
noncomputable def bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) : Finset (β × α × β) := by
  classical
  exact Finset.univ.filter (fun p =>
    E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)

theorem mem_bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) (p : β × α × β) :
    p ∈ bipartiteFourPaths E x y ↔ E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2 := by
  classical
  simp [bipartiteFourPaths]

/-- Counting paths by their middle vertex gives the product of the two codegrees. -/
theorem bipartiteFourPaths_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) :
    (bipartiteFourPaths E x y).card =
      ∑ u, bipartiteCodegree E x u * bipartiteCodegree E u y := by
  classical
  simp only [bipartiteFourPaths, bipartiteCodegree, Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h1 : E x b <;> by_cases h2 : E u b <;>
    by_cases h3 : E u c <;> by_cases h4 : E y c <;> simp [h1, h2, h3, h4]

/-- Each common good middle vertex contributes at least the square of the
codegree threshold many distinct paths. -/
theorem bipartiteFourPaths_card_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 * τ ^ 2 ≤ (bipartiteFourPaths E x y).card := by
  classical
  apply (mul_le_mul_of_nonneg_right (bipartiteCommonGood_card_lower E τ Y hx hy)
    (sq_nonneg τ)).trans
  calc
    _ = ∑ _u ∈ bipartiteCommonGood E τ Y x y, τ ^ 2 := by simp
    _ ≤ ∑ u ∈ bipartiteCommonGood E τ Y x y,
        (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hgood := (mem_bipartiteCommonGood E τ Y x y u).mp hu
      rw [pow_two, bipartiteCodegree_symm E u y]
      exact mul_le_mul hgood.2.1 hgood.2.2 hτ (Nat.cast_nonneg _)
    _ ≤ ∑ u, (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by exact_mod_cast (bipartiteFourPaths_card E x y).symm

/-- The quantitative path count at the exact source codegree threshold. -/
theorem bipartite_retained_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (_hη : 0 ≤ η) (Y : Finset α)
    (hY : η * n / 2 ≤ (Y.card : ℝ)) {x y : α}
    (hx : x ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y)
    (hy : y ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y) :
    η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  have h := bipartiteFourPaths_card_lower E
    (τ := η ^ 2 * n / 100000) (by positivity) Y hx hy
  calc
    _ = (η * n / 2) / 2 * (η ^ 2 * n / 100000) ^ 2 := by ring
    _ ≤ (Y.card : ℝ) / 2 * (η ^ 2 * n / 100000) ^ 2 := by gcongr
    _ ≤ _ := h

/-! ### Dense four-path theorem and proper colors -/

/-- Blueprint `lem:four-paths`, lines 668-679. Both bounds use the same
universal constant `1/40000000000`; paths may repeat vertices. -/
theorem bipartite_dense_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ S : Finset α, η * n / 40000000000 ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨b, hY, hS, _⟩ := bipartite_dense_retained_neighborhood E
    (Nat.pos_of_ne_zero hn) hη hα hβ hedges
  refine ⟨bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b), ?_, ?_⟩
  · have hpos : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    linarith only [hS]
  · intro x hx y hy
    exact bipartite_retained_four_paths E hη.le _ hY hx hy

/-- Properness means that an incident color determines the opposite endpoint
at a vertex in either part of a bipartite graph. -/
def ProperBipartiteColoring {α β γ : Type*} (E : α → β → Prop)
    (color : α → β → γ) : Prop :=
  (∀ a b b', E a b → E a b' → color a b = color a b' → b = b') ∧
  (∀ a a' b, E a b → E a' b → color a b = color a' b → a = a')

/-- The ordered colors along a four-step path, including the final endpoint. -/
def bipartitePathColors {α β γ : Type*} (color : α → β → γ)
    (x y : α) (p : β × α × β) : γ × γ × γ × γ :=
  (color x p.1, color p.2.1 p.1, color p.2.1 p.2.2, color y p.2.2)

/-- Blueprint `lem:four-paths`, lines 679-680: a start vertex and four ordered
colors recover all three interior vertices and the final endpoint. -/
theorem bipartite_proper_color_recovery {α β γ : Type*}
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    {x y y' : α} {p q : β × α × β}
    (hp : E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)
    (hq : E x q.1 ∧ E q.2.1 q.1 ∧ E q.2.1 q.2.2 ∧ E y' q.2.2)
    (hc : bipartitePathColors color x y p = bipartitePathColors color x y' q) :
    p = q ∧ y = y' := by
  rcases p with ⟨b, u, c⟩
  rcases q with ⟨b', u', c'⟩
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg (fun z : γ × γ × γ × γ => z.2.1) hc
  have h3 := congrArg (fun z : γ × γ × γ × γ => z.2.2.1) hc
  have h4 := congrArg (fun z : γ × γ × γ × γ => z.2.2.2) hc
  have hb : b = b' := hproper.1 x b b' hp.1 hq.1 h1
  subst b'
  have hu : u = u' := hproper.2 u u' b hp.2.1 hq.2.1 h2
  subst u'
  have hcc : c = c' := hproper.1 u c c' hp.2.2.1 hq.2.2.1 h3
  subst c'
  exact ⟨rfl, hproper.2 y y' c hp.2.2.2 hq.2.2.2 h4⟩

theorem bipartitePathColors_injOn {α β γ : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    (x y : α) : Set.InjOn (bipartitePathColors color x y) (bipartiteFourPaths E x y) := by
  intro p hp q hq hc
  exact (bipartite_proper_color_recovery E color hproper
    ((mem_bipartiteFourPaths E x y p).mp hp)
    ((mem_bipartiteFourPaths E x y q).mp hq) hc).1

/-! ### Popular sums and the energy graph -/

/-- Number of ordered representations of a group element as a sum of two
elements of the given finite set. -/
def sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card

theorem sumRepresentationCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : sumRepresentationCount A s ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq he
    apply Prod.ext he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact add_left_cancel (he ▸ hp'.trans hq'.symm)

theorem sum_sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∑ s ∈ A + A, sumRepresentationCount A s = A.card ^ 2 := by
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_eq_self.mpr]
  · simp [pow_two]
  · intro p hp
    exact Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2

theorem addEnergy_eq_sum_representation_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Finset.addEnergy A A = ∑ s ∈ A + A, sumRepresentationCount A s ^ 2 :=
  Finset.addEnergy_eq_sum_sq' A A

/-- Popular sums at a real threshold; restricting to the sumset makes this
finite even when the ambient abelian group is infinite. -/
noncomputable def popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : Finset G := by
  classical
  exact (A + A).filter (fun s => t ≤ (sumRepresentationCount A s : ℝ))

theorem mem_popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (s : G) :
    s ∈ popularSums A t ↔ s ∈ A + A ∧ t ≤ (sumRepresentationCount A s : ℝ) := by
  classical
  simp [popularSums]

theorem popularSums_mass_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_sumRepresentationCount A

theorem popularSums_card_mul_threshold_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : (popularSums A t).card * t ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ = ∑ _s ∈ popularSums A t, t := by simp
    _ ≤ ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      exact ((mem_popularSums A t s).mp hs).2
    _ ≤ _ := popularSums_mass_le A t

/-- Splitting at the popularity threshold bounds the energy by the popular
mass times `|A|`, plus the threshold times the total representation mass. -/
theorem addEnergy_le_popular_mass {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    (Finset.addEnergy A A : ℝ) ≤
      A.card * (∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ)) +
        t * (A.card : ℝ) ^ 2 := by
  classical
  have he : (Finset.addEnergy A A : ℝ) =
      ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_representation_sq A
  have hm : ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_sumRepresentationCount A
  rw [he, popularSums, Finset.sum_filter]
  rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hr : 0 ≤ (sumRepresentationCount A s : ℝ) := Nat.cast_nonneg _
  have hrn : (sumRepresentationCount A s : ℝ) ≤ A.card := by
    exact_mod_cast sumRepresentationCount_le A s
  split_ifs with hs
  · nlinarith only [mul_nonneg ht hr, hrn]
  · have hrt := (not_le.mp hs).le
    nlinarith

/-- Blueprint `lem:BSG`, lines 685-692: at threshold `|A|/(2K)`, the popular
sumset has at most `2K|A|` elements. -/
theorem popularSums_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K) :
    ((popularSums A ((A.card : ℝ) / (2 * K))).card : ℝ) ≤ 2 * K * A.card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := popularSums_card_mul_threshold_le A ((A.card : ℝ) / (2 * K))
  have ht : 0 < (A.card : ℝ) / (2 * K) := by positivity
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    _ ≤ (A.card : ℝ) ^ 2 := h
    _ = _ := by field_simp

/-- The energy hypothesis forces at least `|A|^2/(2K)` popular ordered pairs. -/
theorem popularSums_mass_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (A.card : ℝ) ^ 2 / (2 * K) ≤
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := addEnergy_le_popular_mass A (t := (A.card : ℝ) / (2 * K)) (by positivity)
  apply (mul_le_mul_iff_right₀ hn).mp
  have hid : (A.card : ℝ) * ((A.card : ℝ) ^ 2 / (2 * K)) +
      (A.card : ℝ) / (2 * K) * (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ 3 / K := by ring
  linarith

/-- Graph on two copies of `A`, colored by sums belonging to the popular set. -/
def popularSumGraph {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (a b : A) : Prop := (a : G) + (b : G) ∈ popularSums A t

theorem popularSumGraph_edge_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    bipartiteEdgeCount (popularSumGraph A t) =
      ∑ s ∈ popularSums A t, sumRepresentationCount A s := by
  classical
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  unfold bipartiteEdgeCount
  apply Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G)))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpD⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    refine ⟨(⟨p.1, ha⟩, ⟨p.2, hb⟩), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩

theorem popularSumGraph_proper {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ProperBipartiteColoring (popularSumGraph A t) (fun a b : A => (a : G) + (b : G)) := by
  constructor
  · intro a b b' _ _ h
    exact Subtype.ext (add_left_cancel h)
  · intro a a' b _ _ h
    exact Subtype.ext (add_right_cancel h)

/-- Blueprint `lem:BSG`, lines 685-692: the popular-sum graph has density
at least `1/(2K)`, and addition gives a proper edge coloring. -/
theorem popularSumGraph_dense {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (1 / (2 * K)) * (A.card : ℝ) ^ 2 ≤
      bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) := by
  have h := popularSums_mass_lower A hA hK henergy
  have he : (bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) : ℝ) =
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
    exact_mod_cast popularSumGraph_edge_count A ((A.card : ℝ) / (2 * K))
  rw [he]
  convert h using 1; ring

/-! ### Encoding paths for distinct differences -/

/-- Alternating four sum colors recovers the difference of the endpoints. -/
theorem sumPathColors_alternating {G : Type*} [AddCommGroup G]
    {A : Finset G} (x y : A) (p : A × A × A) :
    let c := bipartitePathColors (fun a b : A => (a : G) + (b : G)) x y p
    c.1 - c.2.1 + c.2.2.1 - c.2.2.2 = (x : G) - (y : G) := by
  dsimp [bipartitePathColors]
  abel

/-- Blueprint `lem:BSG`, lines 693-697. For one chosen endpoint pair per
difference, all four-step paths inject into ordered quadruples of popular
sums. Consequently the difference count times any uniform path lower bound
is at most the fourth power of the number of popular sums. -/
theorem popularSumGraph_difference_card_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (S : Finset A) (L : ℝ)
    (hpaths : ∀ x ∈ S, ∀ y ∈ S, L ≤ (bipartiteFourPaths (popularSumGraph A t) x y).card) :
    (((S.image (fun a : A => (a : G))) - (S.image (fun a : A => (a : G)))).card : ℝ) * L ≤
      ((popularSums A t).card : ℝ) ^ 4 := by
  classical
  let T : Finset G := S.image (fun a : A => (a : G))
  let Δ : Finset G := T - T
  have hend : ∀ d : Δ, ∃ x ∈ S, ∃ y ∈ S, (x : G) - (y : G) = (d : G) := by
    intro d
    rcases Finset.mem_sub.mp d.property with ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, hab⟩
  choose x hx y hy hxy using hend
  let P : Finset (Σ _d : Δ, A × A × A) :=
    Finset.univ.sigma (fun d => bipartiteFourPaths (popularSumGraph A t) (x d) (y d))
  let colors : (Σ _d : Δ, A × A × A) → G × G × G × G := fun p =>
    bipartitePathColors (fun a b : A => (a : G) + (b : G)) (x p.1) (y p.1) p.2
  have hmap : Set.MapsTo colors P
      ((popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t) :
        Finset (G × G × G × G)) := by
    intro p hp
    have hedges := (mem_bipartiteFourPaths _ _ _ _).mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨hedges.1, Finset.mem_product.mpr
      ⟨hedges.2.1, Finset.mem_product.mpr ⟨hedges.2.2.1, hedges.2.2.2⟩⟩⟩
  have hinj : Set.InjOn colors P := by
    rintro ⟨d, p⟩ hp ⟨d', q⟩ hq hc
    have halt := congrArg (fun c : G × G × G × G => c.1 - c.2.1 + c.2.2.1 - c.2.2.2) hc
    have hd : d = d' := by
      apply Subtype.ext
      rw [← hxy d, ← hxy d']
      simpa only [colors, sumPathColors_alternating] using halt
    subst d'
    have hp' := (Finset.mem_sigma.mp hp).2
    have hq' := (Finset.mem_sigma.mp hq).2
    have heq := bipartitePathColors_injOn (popularSumGraph A t)
      (fun a b : A => (a : G) + (b : G)) (popularSumGraph_proper A t) (x d) (y d) hp' hq' hc
    exact congrArg (Sigma.mk d) heq
  have hcard := Finset.card_le_card_of_injOn colors hmap hinj
  have hlower : (Δ.card : ℝ) * L ≤ (P.card : ℝ) := by
    calc
      _ = ∑ _d : Δ, L := by simp
      _ ≤ ∑ d : Δ, ((bipartiteFourPaths (popularSumGraph A t) (x d) (y d)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        exact hpaths (x d) (hx d) (y d) (hy d)
      _ = _ := by simp only [P, Finset.card_sigma, Nat.cast_sum]
  change (Δ.card : ℝ) * L ≤ _
  apply hlower.trans
  have hu : (P.card : ℝ) ≤
      ((popularSums A t).card : ℝ) * ((popularSums A t).card *
        ((popularSums A t).card * (popularSums A t).card)) := by
    exact_mod_cast (by simpa only [Finset.card_product] using hcard)
  convert hu using 1; ring

/-! ### Energy to a small difference set -/

/-- Blueprint `lem:BSG`, lines 683-698: if a nonempty finite subset of an
abelian group has additive energy at least `|A|^3/K`, it has a subset of
size at least `|A|/(80000000000 K)` whose difference set has size at most
`10^25 K^10` times its own size. The two numerical constants are universal. -/
theorem balog_szemeredi_gowers {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    ∃ S : Finset G, S ⊆ A ∧ (A.card : ℝ) / (80000000000 * K) ≤ S.card ∧
      ((S - S).card : ℝ) ≤ (10 : ℝ) ^ 25 * K ^ 10 * S.card := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let t : ℝ := (A.card : ℝ) / (2 * K)
  let η : ℝ := 1 / (2 * K)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨S, hS, hpaths⟩ := bipartite_dense_four_paths (popularSumGraph A t) hη
    (n := A.card) (by simp) (by simp) (popularSumGraph_dense A hA hKpos henergy)
  let T : Finset G := S.image (fun a : A => (a : G))
  have hcardT : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : T ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact b.property
  have hsize : (A.card : ℝ) / (80000000000 * K) ≤ T.card := by
    rw [hcardT]
    convert hS using 1; dsimp [η]; ring
  refine ⟨T, hsub, hsize, ?_⟩
  let L : ℝ := η ^ 5 * (A.card : ℝ) ^ 3 / 40000000000
  have hL : 0 < L := by dsimp [L]; positivity
  have hcount : ((T - T).card : ℝ) * L ≤ ((popularSums A t).card : ℝ) ^ 4 :=
    popularSumGraph_difference_card_bound A t S L hpaths
  have hD : ((popularSums A t).card : ℝ) ≤ 2 * K * A.card := popularSums_card_le A hA hKpos
  have hD4 : ((popularSums A t).card : ℝ) ^ 4 ≤ (2 * K * A.card) ^ 4 := by
    gcongr
  have hfirst : ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      _ ≤ ((popularSums A t).card : ℝ) ^ 4 := hcount
      _ ≤ (2 * K * A.card) ^ 4 := hD4
      _ = _ := by dsimp [L, η]; field_simp; ring
  have hnT : (A.card : ℝ) ≤ 80000000000 * K * T.card := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 80000000000 * K by positivity)).mp hsize
    nlinarith only [h]
  calc
    ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := hfirst
    _ ≤ 20480000000000 * K ^ 9 * (80000000000 * K * T.card) := by
      exact mul_le_mul_of_nonneg_left hnT (by positivity)
    _ = 1638400000000000000000000 * K ^ 10 * T.card := by ring
    _ ≤ (10 : ℝ) ^ 25 * K ^ 10 * T.card := by
      gcongr
      norm_num

end KcFifthBsg
namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable section

def convolve (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ a ∈ A, if z - a ∈ A then f a * g (z - a) else 0

def convolutionEnergy (A : Finset ℤ) (f : ℤ → ℝ) : ℝ :=
  ∑ z ∈ A + A, convolve A f f z ^ 2

theorem convolve_eq_filter (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) :
    convolve A f g z = ∑ a ∈ A.filter (fun a => z - a ∈ A), f a * g (z - a) :=
  (Finset.sum_filter _ _).symm

private theorem convolve_comm (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) :
    convolve A f g z = convolve A g f z := by
  rw [convolve_eq_filter, convolve_eq_filter]
  refine Finset.sum_bij (fun a _ => z - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    simpa only [sub_sub_cancel] using ha.symm
  · intro a ha b hb hab
    omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨z - b, Finset.mem_filter.mpr (by simpa only [sub_sub_cancel] using hb.symm),
      sub_sub_cancel _ _⟩
  · intro a ha
    simp only [sub_sub_cancel, mul_comm]

private theorem convolve_add_left (A : Finset ℤ) (f g h : ℤ → ℝ) (z : ℤ) :
    convolve A (fun x => f x + g x) h z = convolve A f h z + convolve A g h z := by
  simp only [convolve_eq_filter, add_mul, Finset.sum_add_distrib]

private theorem convolve_mono_right {A : Finset ℤ} {f g h : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hgh : ∀ a ∈ A, g a ≤ h a) (z : ℤ) :
    convolve A f g z ≤ convolve A f h z := by
  rw [convolve_eq_filter, convolve_eq_filter]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
  exact mul_le_mul_of_nonneg_left (hgh _ hza) (hf _ ha)

private theorem convolve_nonneg {A : Finset ℤ} {f g : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hg : ∀ a ∈ A, 0 ≤ g a) (z : ℤ) :
    0 ≤ convolve A f g z := by
  rw [convolve_eq_filter]
  apply Finset.sum_nonneg
  intro a ha
  obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
  exact mul_nonneg (hf _ ha) (hg _ hza)

private theorem sum_translate (A : Finset ℤ) (g : ℤ → ℝ) {a : ℤ} (ha : a ∈ A) :
    (∑ z ∈ A + A, if z - a ∈ A then g (z - a) else 0) = ∑ b ∈ A, g b := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => z - a) ?_ ?_ ?_ ?_
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro u hu v hv huv
    omega
  · intro b hb
    exact ⟨a + b, Finset.mem_filter.mpr
      ⟨Finset.add_mem_add ha hb, by simpa only [add_sub_cancel_left]⟩, by omega⟩
  · intro z hz
    rfl

private theorem convolve_young {A : Finset ℤ} {f g : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) :
    (∑ z ∈ A + A, convolve A f g z ^ 2) ≤
      (∑ a ∈ A, f a) ^ 2 * (∑ b ∈ A, g b ^ 2) := by
  let M : ℝ := ∑ a ∈ A, f a
  have hcs (z : ℤ) : convolve A f g z ^ 2 ≤
      M * ∑ a ∈ A, f a * (if z - a ∈ A then g (z - a) ^ 2 else 0) := by
    unfold convolve
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact hf
    · intro a ha
      exact mul_nonneg (hf a ha) (by split <;> positivity)
    · intro a ha
      split
      · rw [mul_pow]
        exact le_of_eq (by ring)
      · simp
  calc
    (∑ z ∈ A + A, convolve A f g z ^ 2) ≤
        ∑ z ∈ A + A, M * (∑ a ∈ A, f a * (if z - a ∈ A then g (z - a) ^ 2 else 0)) :=
      Finset.sum_le_sum (fun z _ => hcs z)
    _ = M ^ 2 * (∑ b ∈ A, g b ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a ha =>
        congrArg (fun t => f a * t) (sum_translate A (fun b => g b ^ 2) ha)),
        ← Finset.sum_mul, ← mul_assoc, ← pow_two]

private theorem repr_eq_card (U : Finset ℤ) (z : ℤ) :
    (U.filter (fun a => z - a ∈ U)).card =
      ((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card := by
  refine Finset.card_bij (fun a _ => (a, z - a)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hza⟩, by omega⟩
  · intro a ha b hb hab
    exact congrArg Prod.fst hab
  · rintro ⟨a, b⟩ hab
    obtain ⟨hab, hs⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change a + b = z at hs
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, ?_⟩
    · simpa only [show z - a = b by omega] using hb
    · congr 1
      omega

private theorem convolve_truncated_sq {A U : Finset ℤ} (hU : U ⊆ A) {f : ℤ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a ∈ U, 0 ≤ f a ∧ f a ≤ M) :
    convolutionEnergy A (fun a => if a ∈ U then f a else 0) ≤ M ^ 4 * U.addEnergy U := by
  let g : ℤ → ℝ := fun a => if a ∈ U then f a else 0
  have hg : ∀ z, convolve A g g z = ∑ a ∈ U.filter (fun a => z - a ∈ U), f a * f (z - a) := by
    intro z
    rw [convolve_eq_filter]
    have hsub : U.filter (fun a => z - a ∈ U) ⊆ A.filter (fun a => z - a ∈ A) := by
      intro a ha
      obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hU ha, hU hza⟩
    calc
      _ = ∑ a ∈ U.filter (fun a => z - a ∈ U), g a * g (z - a) := by
        symm
        refine Finset.sum_subset hsub ?_
        intro a _ hnot
        simp only [Finset.mem_filter, not_and] at hnot
        by_cases ha' : a ∈ U
        · simp [g, ha', hnot ha']
        · simp [g, ha']
      _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
        simp [g, ha, hza]
  have hz (z : ℤ) : convolve A g g z ≤ M ^ 2 *
      (((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card : ℝ) := by
    rw [hg, ← repr_eq_card]
    calc
      _ ≤ ∑ a ∈ U.filter (fun a => z - a ∈ U), M ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
        rw [pow_two]
        exact mul_le_mul (hf _ ha).2 (hf _ hza).2 (hf _ hza).1 hM
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgn : ∀ a ∈ A, 0 ≤ g a := by
    intro a ha
    by_cases hu : a ∈ U
    · simpa [g, hu] using (hf a hu).1
    · simp [g, hu]
  let R : ℤ → ℕ := fun z => ((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card
  have hsum : (∑ z ∈ A + A, (R z : ℝ) ^ 2) = U.addEnergy U := by
    rw [Finset.addEnergy_eq_sum_sq', Nat.cast_sum]
    push_cast
    symm
    refine Finset.sum_subset (by gcongr) ?_
    intro z hz hz'
    have hzero : R z = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.filter_eq_empty_iff.mpr (by
        rintro ⟨a, b⟩ hab hab'
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact hz' (hab' ▸ Finset.add_mem_add ha hb))
    change (R z : ℝ) ^ 2 = 0
    simp [hzero]
  change (∑ z ∈ A + A, convolve A g g z ^ 2) ≤ _
  calc
    _ ≤ ∑ z ∈ A + A, (M ^ 2 * (R z : ℝ)) ^ 2 :=
      Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (convolve_nonneg hgn hgn z) (hz z) 2)
    _ = _ := by simp_rw [mul_pow, ← pow_mul, ← Finset.mul_sum, hsum]

private theorem energy_le_cube (U : Finset ℤ) : U.addEnergy U ≤ U.card ^ 3 := by
  let Q := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter
    (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1.1 + x.2.1 = x.1.2 + x.2.2)
  change Q.card ≤ U.card ^ 3
  let φ (x : (ℤ × ℤ) × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1.1, x.1.2, x.2.1)
  have h := Finset.card_le_card_of_injOn (t := U ×ˢ (U ×ˢ U)) φ (s := Q) (by
    intro x hx
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨hc, Finset.mem_product.mpr ⟨hd, (Finset.mem_product.mp hb).1⟩⟩)
    (by
      rintro ⟨⟨a,b⟩,c,d⟩ hx ⟨⟨u,v⟩,w,z⟩ hy h
      have hx' : a + c = b + d := (Finset.mem_filter.mp hx).2
      have hy' : u + w = v + z := (Finset.mem_filter.mp hy).2
      obtain ⟨rfl, rfl, rfl⟩ : a = u ∧ b = v ∧ c = w := by simpa [φ] using h
      have hdz : d = z := by omega
      subst z
      rfl)
  simpa [pow_succ, Nat.mul_assoc] using h

private theorem sq_le_twice_add {a b c d : ℝ} (ha : 0 ≤ a) (hle : a ≤ b + 2 * (c + d)) :
    a ^ 2 ≤ 2 * b ^ 2 + 16 * (c ^ 2 + d ^ 2) := by
  calc
    a ^ 2 ≤ (b + 2 * (c + d)) ^ 2 := pow_le_pow_left₀ ha hle 2
    _ ≤ _ := by nlinarith only [sq_nonneg (b - 2 * (c + d)), sq_nonneg (c - d)]

private theorem truncate_energy {A : Finset ℤ} {f : ℤ → ℝ} {P K : ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hmass : ∑ a ∈ A, f a = 1)
    (hP : P = ∑ a ∈ A, f a ^ 2) (hPpos : 0 < P)
    (hK : 1 ≤ K) (henergy : P / K ≤ convolutionEnergy A f) :
    ∃ U : Finset ℤ, U ⊆ A ∧ (∀ a ∈ U, P / (64 * K) ≤ f a) ∧
      P / (4 * K) ≤ (64 * K * P) ^ 4 * U.addEnergy U ∧
      (U.card : ℝ) * (P / (64 * K)) ≤ 1 := by
  let t := 64 * K
  let U := A.filter (fun a => P / t ≤ f a ∧ f a ≤ t * P)
  let g : ℤ → ℝ := fun a => if a ∈ U then f a else 0
  let lo : ℤ → ℝ := fun a => if f a < P / t then f a else 0
  let hi : ℤ → ℝ := fun a => if t * P < f a then f a else 0
  have hKpos : 0 < K := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have hends : P / t ≤ t * P := by
    calc
      _ ≤ P := div_le_self hPpos.le ht1
      _ = 1 * P := (one_mul P).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ht1 hPpos.le
  have hnon {B : ℤ → Prop} [DecidablePred B] :
      ∀ a ∈ A, 0 ≤ (if B a then f a else 0) :=
    fun a ha => by split <;> first | exact hf a ha | exact le_refl 0
  have hle {B : ℤ → Prop} [DecidablePred B] :
      ∀ a ∈ A, (if B a then f a else 0) ≤ f a :=
    fun a ha => by split <;> first | exact le_refl _ | exact hf a ha
  have hpart (a : ℤ) (ha : a ∈ A) : f a = g a + (lo a + hi a) := by
    dsimp only [g, lo, hi]
    have hm : a ∈ U ↔ P / t ≤ f a ∧ f a ≤ t * P := by simp [U, ha]
    by_cases hl : f a < P / t
    · have hu : ¬ t * P < f a := not_lt.mpr (hl.le.trans hends)
      have hn : a ∉ U := fun h => hl.not_ge (hm.mp h).1
      simp [hn, hl, hu]
    · by_cases hu : t * P < f a
      · have hn : a ∉ U := fun h => hu.not_ge (hm.mp h).2
        simp [hn, hl, hu]
      · have hy : a ∈ U := hm.mpr ⟨le_of_not_gt hl, le_of_not_gt hu⟩
        simp [hy, hl, hu]
  have hsplit (k : ℤ → ℝ) (z : ℤ) :
      convolve A f k z = convolve A g k z + (convolve A lo k z + convolve A hi k z) := by
    rw [← convolve_add_left, ← convolve_add_left]
    simp only [convolve_eq_filter]
    exact Finset.sum_congr rfl (fun a ha => congrArg (fun a' => a' * k (z-a))
      (hpart a (Finset.mem_filter.mp ha).1))
  have hpoint (z : ℤ) : convolve A f f z ^ 2 ≤
      2 * convolve A g g z ^ 2 + 16 * (convolve A lo f z ^ 2 + convolve A hi f z ^ 2) := by
    apply sq_le_twice_add (convolve_nonneg hf hf _)
    rw [hsplit f z, convolve_comm A g f z, hsplit g z, convolve_comm A g g z]
    have hl := convolve_mono_right (hnon (B := fun a => f a < P / t))
      (hle (B := fun a => a ∈ U)) z (f := lo) (g := g)
    have hh := convolve_mono_right (hnon (B := fun a => t * P < f a))
      (hle (B := fun a => a ∈ U)) z (f := hi) (g := g)
    linarith only [hl, hh]
  have hlo : (∑ z ∈ A + A, convolve A lo f z ^ 2) ≤ P / t := by
    simp_rw [convolve_comm A lo f]
    apply (convolve_young (g := lo) hf).trans
    rw [hmass, one_pow, one_mul]
    calc
      _ ≤ ∑ a ∈ A, (P / t) * f a := by
        apply Finset.sum_le_sum
        intro a ha
        dsimp only [lo]
        split
        · rw [pow_two]
          exact mul_le_mul_of_nonneg_right (le_of_lt (by assumption)) (hf _ ha)
        · simpa using mul_nonneg (div_nonneg hPpos.le ht.le) (hf _ ha)
      _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  have hhiMass : (∑ a ∈ A, hi a) ≤ 1 / t := by
    have hs : t * P * (∑ a ∈ A, hi a) ≤ P := by
      rw [Finset.mul_sum]
      refine le_trans ?_ hP.ge
      apply Finset.sum_le_sum
      intro a ha
      dsimp only [hi]
      split
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_lt (by assumption)) (hf _ ha)
      · simp only [mul_zero, sq_nonneg]
    apply (le_div_iff₀ ht).mpr
    apply (mul_le_mul_iff_left₀ hPpos).mp
    linear_combination hs
  have hhi : (∑ z ∈ A + A, convolve A hi f z ^ 2) ≤ P / t ^ 2 := by
    apply (convolve_young (f := hi) hnon).trans
    rw [← hP]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg hnon) hhiMass 2)
      hPpos.le).trans_eq
    rw [div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]
  have hsum := Finset.sum_le_sum (s := A + A) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsmall : 16 * (P / t + P / t ^ 2) ≤ P / (2 * K) := by
    have hst : P / t ^ 2 ≤ P / t := by
      apply div_le_div_of_nonneg_left hPpos.le ht
      nlinarith only [mul_le_mul_of_nonneg_right ht1 ht.le]
    have he : 16 * (P / t + P / t) = P / (2 * K) := by
      dsimp [t]
      field_simp
      ring
    linarith only [hst, he]
  have hmiddle : P / (4 * K) ≤ convolutionEnergy A g := by
    have hscale : P / K = 2 * (P / (4 * K)) + P / (2 * K) := by ring
    unfold convolutionEnergy at henergy ⊢
    linarith only [henergy, hsum, hlo, hhi, hsmall, hscale]
  have hU : U ⊆ A := Finset.filter_subset _ _
  refine ⟨U, hU, fun a ha => (Finset.mem_filter.mp ha).2.1, ?_, ?_⟩
  · exact hmiddle.trans (convolve_truncated_sq hU (mul_nonneg ht.le hPpos.le)
      (fun a ha => ⟨hf a (hU ha), (Finset.mem_filter.mp ha).2.2⟩))
  · change (U.card : ℝ) * (P / t) ≤ 1
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hmass]
    exact (Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2.1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hU (fun a ha _ => hf a ha))

set_option maxRecDepth 4000 in
/-- A probability distribution with a large convolution moment has a large
subset of its support with controlled difference set and weights bounded below. -/
theorem weighted_small_doubling {A : Finset ℤ} {f : ℤ → ℝ} {P K : ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hmass : ∑ a ∈ A, f a = 1)
    (hP : P = ∑ a ∈ A, f a ^ 2) (hPpos : 0 < P)
    (hK : 1 ≤ K) (henergy : P / K ≤ convolutionEnergy A f) :
    let D : ℝ := 10 ^ 165 * K ^ 80
    ∃ S : Finset ℤ, S ⊆ A ∧ S.Nonempty ∧
      1 / (D * P) ≤ (S.card : ℝ) ∧ ((S - S).card : ℝ) ≤ D * S.card ∧
      ∀ s ∈ S, P / (64 * K) ≤ f s := by
  classical
  let t : ℝ := 64 * K
  let Q : ℝ := 10 ^ 14 * K ^ 8
  let D : ℝ := 10 ^ 165 * K ^ 80
  have hKpos := zero_lt_one.trans_le hK
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith only [hK]
  have hQ₁ : 1 ≤ Q := by dsimp [Q]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hQ := zero_lt_one.trans_le hQ₁
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨U, hUA, hUweight, hUenergy, hUmul⟩ := truncate_energy hf hmass hP hPpos hK henergy
  change P / (4 * K) ≤ (t * P) ^ 4 * U.addEnergy U at hUenergy
  change (U.card : ℝ) * (P / t) ≤ 1 at hUmul
  have hUcard : (U.card : ℝ) ≤ t / P := by
    apply (le_div_iff₀ hPpos).mpr
    have hh : (U.card : ℝ) * P / t ≤ 1 := by simpa only [mul_div_assoc] using hUmul
    simpa only [one_mul] using (div_le_iff₀ ht).mp hh
  have hscale : 4 * K * t ^ 7 ≤ Q := calc
    _ = (4 * 64 ^ 7 : ℝ) * K ^ 8 := by dsimp [t]; ring
    _ ≤ Q := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hUr : (t / P) ^ 3 / Q ≤ (U.addEnergy U : ℝ) := calc
    _ ≤ (t / P) ^ 3 / (4 * K * t ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hscale
    _ = (P / (4 * K)) / (t * P) ^ 4 := by
      field_simp [ht.ne', hPpos.ne', hKpos.ne']
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hUenergy)
  have hUcube : (U.addEnergy U : ℝ) ≤ (U.card : ℝ) ^ 3 := by exact_mod_cast energy_le_cube U
  have hUlo : 1 / (Q * P) ≤ (U.card : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) U.card) hUcard 2
    have hc : (t / P) ^ 3 / Q ≤ (U.card : ℝ) * (t / P) ^ 2 := by
      refine (hUr.trans hUcube).trans ?_
      simpa only [pow_succ _ 2, mul_comm ((U.card : ℝ) ^ 2)] using
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) U.card)
    have hcancel : t / (Q * P) ≤ (U.card : ℝ) := by
      apply (mul_le_mul_iff_left₀ (show 0 < (t / P) ^ 2 by positivity)).mp
      have heq : t / (Q * P) * (t / P) ^ 2 = (t / P) ^ 3 / Q := by ring
      rwa [heq]
    exact (div_le_div_of_nonneg_right ht₁ (by positivity)).trans hcancel
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < U.card from (by positivity : 0 < 1 / (Q * P)).trans_le hUlo))
  have hUE : (U.card : ℝ) ^ 3 / Q ≤ (U.addEnergy U : ℝ) := by
    refine le_trans ?_ hUr
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hUcard 3) hQ.le
  obtain ⟨S, hSU, hSsize, hSD⟩ := KcFifthBsg.balog_szemeredi_gowers U hUne hQ₁ hUE
  have hQscale : (80000000000 : ℝ) * Q ^ 2 ≤ D := by
    calc
      _ = (80000000000 * (10 : ℝ) ^ 28) * K ^ 16 := by dsimp [Q]; ring
      _ ≤ (10 : ℝ) ^ 165 * K ^ 80 := by gcongr <;> norm_num
  have hSlo : 1 / (D * P) ≤ (S.card : ℝ) := calc
    _ ≤ 1 / (80000000000 * Q ^ 2 * P) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right hQscale hPpos.le
    _ = (1 / (Q * P)) / (80000000000 * Q) := by ring
    _ ≤ (U.card : ℝ) / (80000000000 * Q) := div_le_div_of_nonneg_right hUlo (by positivity)
    _ ≤ _ := hSsize
  have hSne : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < S.card from (by positivity : 0 < 1 / (D * P)).trans_le hSlo))
  refine ⟨S, hSU.trans hUA, hSne, hSlo, ?_, fun s hs => hUweight s (hSU hs)⟩
  convert hSD using 1
  dsimp [D, Q]
  ring

end

end KcFifthLog


namespace GoldbachWork
open scoped BigOperators Pointwise

/-- The finite positive-mass inverse lemma in sum-doubling form.
The universal exponent is deliberately nonoptimal. -/
theorem weighted_inverse_sumset {A : Finset ℤ} {f : ℤ → ℝ} {P K : ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hmass : ∑ a ∈ A, f a = 1)
    (hP : P = ∑ a ∈ A, f a ^ 2) (hPpos : 0 < P)
    (hK : 1 ≤ K) (henergy : P / K ≤ KcFifthLog.convolutionEnergy A f) :
    let F : ℝ := (2*K)^1320
    ∃ S : Finset ℤ, S ⊆ A ∧ S.Nonempty ∧
      1 / (F * P) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ F / P ∧
      ((S + S).card : ℝ) ≤ F * S.card ∧
      ∀ s ∈ S, P / (64 * K) ≤ f s := by
  classical
  let F : ℝ := (2*K)^1320
  let D : ℝ := (10:ℝ)^165*K^80
  have hKpos : 0<K := zero_lt_one.trans_le hK
  have hD : 1≤D := by
    dsimp [D]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hD2 : D^2 ≤ F := by
    calc
      D^2 = (10:ℝ)^330*K^160 := by
        dsimp only [D]
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (16:ℝ)^330*K^1320 := by
        have h1 : (10:ℝ)^330 ≤ 16^330 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h2 : K^160 ≤ K^1320 := pow_le_pow_right₀ hK (by decide)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = F := by
        have h : (16:ℝ)^330 = 2^1320 := by rw [show (16:ℝ)=2^4 by norm_num, ← pow_mul]
        rw [h]
        exact (mul_pow _ _ _).symm
  have h64 : 64*K ≤ F := by
    change 64*K ≤ (2*K)^1320
    have h1 : 64*K ≤ (2*K)^6 := by
      rw [mul_pow]
      have hs : K ≤ K^6 := by simpa only [pow_one] using
        (pow_le_pow_right₀ hK (by decide : 1≤6) : K^1 ≤ K^6)
      convert (mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤2^6 by positivity)) using 1;
        norm_num
    exact h1.trans (pow_le_pow_right₀ (show 1≤2*K by linarith only [hK]) (by decide))
  obtain ⟨S, hSA, hSne, hSlo, hSdiff, hSweight⟩ :=
    KcFifthLog.weighted_small_doubling hf hmass hP hPpos hK henergy
  change 1/(D*P) ≤ (S.card:ℝ) at hSlo
  change ((S-S).card:ℝ) ≤ D*S.card at hSdiff
  have hSc : (0:ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hDle : D ≤ F := by
    have hh : D^1 ≤ D^2 := pow_le_pow_right₀ hD (by decide)
    exact (by simpa only [pow_one] using hh.trans hD2)
  have hSbig : (S.card:ℝ)*(P/(64*K)) ≤ 1 := by
    calc
      _ = ∑ _ ∈ S, P/(64*K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum hSweight
      _ ≤ ∑ x ∈ A, f x := Finset.sum_le_sum_of_subset_of_nonneg hSA (fun x hx _ => hf x hx)
      _ = 1 := hmass
  have hScap : (S.card:ℝ) ≤ 64*K/P := by
    have hh := (div_le_iff₀ (show 0<64*K by positivity)).mp
      (show (S.card:ℝ)*P/(64*K) ≤ 1 by simpa only [mul_div_assoc] using hSbig)
    exact (le_div_iff₀ hPpos).mpr (by simpa using hh)
  have hSsum : ((S+S).card:ℝ) ≤ D^2 * S.card := by
    have hpr := (NNRat.cast_le (K := ℝ)).mpr
      (Finset.pluennecke_ruzsa_inequality_nsmul_sub hSne S 2)
    push_cast at hpr
    rw [two_nsmul] at hpr
    exact hpr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hSc).mpr hSdiff) _) hSc.le)
  refine ⟨S, hSA, hSne, ?_, ?_, ?_, hSweight⟩
  · exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hDle hPpos.le)).trans hSlo
  · exact hScap.trans (div_le_div_of_nonneg_right h64 hPpos.le)
  · exact hSsum.trans (mul_le_mul_of_nonneg_right hD2 hSc.le)

end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TupleMoments
namespace GoldbachWork
open scoped BigOperators

def natToIntEmbedding : ℕ ↪ ℤ :=
  ⟨fun n => (n:ℤ), fun _ _ h => Int.ofNat_inj.mp h⟩

def natTupleToInt (j : ℕ) : (Fin j → ℕ) ↪ (Fin j → ℤ) :=
  ⟨fun f i => natToIntEmbedding (f i), fun f g h =>
    funext fun i => natToIntEmbedding.injective (congrFun h i)⟩

/-- Casting an entire progression from natural to integer coordinates
preserves ordered tuple counts and every equality of tuple sums. -/
theorem natural_integer_tuple_energy (B : Finset ℕ) (j : ℕ) :
    KcFifthLog.energy j (B.map natToIntEmbedding) =
      ∑ f∈Fintype.piFinset (fun _ : Fin j => B),
        ∑ g∈Fintype.piFinset (fun _ : Fin j => B),
          if (∑ i, f i) = (∑ i, g i) then (1:ℝ) else 0 := by
  classical
  let F := Fintype.piFinset (fun _ : Fin j => B)
  let E := natTupleToInt j
  have hF : F.map E = Fintype.piFinset (fun _ : Fin j => B.map natToIntEmbedding) := by
    ext g
    constructor
    · intro hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.1 hg
      apply Fintype.mem_piFinset.2
      intro i
      exact Finset.mem_map.2 ⟨f i, Fintype.mem_piFinset.1 hf i, rfl⟩
    · intro hg
      have hi (i : Fin j) : ∃ v ∈ B, natToIntEmbedding v=g i :=
        Finset.mem_map.1 (Fintype.mem_piFinset.1 hg i)
      choose v hv he using hi
      refine Finset.mem_map.2 ⟨v,Fintype.mem_piFinset.2 hv,?_⟩
      exact funext he
  unfold KcFifthLog.energy
  rw [← hF]
  simp only [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  have heq : (∑ i, E f i) = (∑ i, E g i) ↔ (∑ i, f i) = (∑ i, g i) := by
    change (∑ i, (f i:ℤ)) = (∑ i, (g i:ℤ)) ↔ (∑ i, f i) = (∑ i, g i)
    exact_mod_cast (Iff.rfl : (∑ i, f i) = (∑ i, g i) ↔ (∑ i, f i) = (∑ i, g i))
  simp only [heq]

end GoldbachWork

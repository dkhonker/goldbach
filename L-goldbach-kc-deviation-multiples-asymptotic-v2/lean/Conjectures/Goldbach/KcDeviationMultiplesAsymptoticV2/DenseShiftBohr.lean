import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.IntegerProbabilityLaw
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropySplitMass
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.GoodShiftSubset
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ShiftedPhaseLaw
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.BohrShiftOverlap
namespace GoldbachWork
open scoped BigOperators Pointwise

/-- A smoothed integer law with entropy gain at most 1/32 yields a
large subset whose pair differences lie in the full narrow spectrum box.
This establishes the probability-to-phase part of Lemma 15. -/
theorem dense_subset_in_narrow_spectrum {Γ : Type}
    (A Y : IntegerLaw) (nu : Γ→ℝ) (eps d : ℝ)
    (he0 : 0≤eps) (he1 : eps^2<1)
    (hA : ∀ x∈A.support, 0≤A.mass x)
    (hgain : (Y.convolve A).entropy-Y.entropy≤1/32)
    (hlower : Real.log (A.support.card:ℝ)-2*d≤A.entropy)
    (hSpec : ∀ γ, 1-eps^2≤‖∑ i∈Y.support, (Y.mass i:ℂ)*unitMode (nu γ) i‖) :
    ∃ S ⊆ A.support, (A.support.card:ℝ)*Real.exp (-4*d)/4≤(S.card:ℝ) ∧
      (∀ x∈S-S, x∈realBohr nu eps) := by
  classical
  let J := (Y.convolve A).support
  let row (a z : ℤ) := if z-a∈Y.support then Y.mass (z-a) else 0
  have hcover (a : ℤ) (ha : a∈A.support) : Y.support.image (fun y => y+a)⊆J := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨(y,a),Finset.mem_product.mpr ⟨hy,ha⟩,rfl⟩
  have hrow0 (a : ℤ) (_ : a∈A.support) (z : ℤ) (_ : z∈J) : 0≤row a z := by
    dsimp [row]
    split_ifs with h
    · exact Y.nonneg _ h
    · exact le_refl _
  have hrow1 (a : ℤ) (ha : a∈A.support) : ∑ z∈J, row a z=1 := by
    calc
      _ = ∑ z∈Y.support.image (fun y => y+a), row a z := by
        symm
        refine Finset.sum_subset (hcover a ha) (fun z _ hz => ?_)
        have h : z-a∉Y.support := fun hh => hz (Finset.mem_image.mpr ⟨z-a,hh,by omega⟩)
        simp [row,h]
      _ = ∑ z∈Y.support, Y.mass z := by
        rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
        exact Finset.sum_congr rfl fun i hi => by simp [row,hi]
      _ = _ := Y.total
  have hY : ∀ a∈A.support, finiteEntropy J (row a)=Y.entropy := by
    intro a ha
    exact entropy_translated_law Y.support J a Y.mass (hcover a ha)
  have hEq :
      (fun z => ∑ i∈A.support, A.mass i*row i z)=(Y.convolve A).mass :=
    funext fun z => (IntegerLaw.convolve_mass_right Y A z).symm
  have hgain' : finiteEntropy J (fun z => ∑ i∈A.support, A.mass i*row i z) -
      (∑ i∈A.support, A.mass i*finiteEntropy J (row i)) ≤ 1/32 := by
    rw [hEq,Finset.sum_congr rfl (fun a ha => by rw [hY a ha]),← Finset.sum_mul,A.total,one_mul]
    exact hgain
  obtain ⟨S,hSA,hwS,hover⟩ := good_shift_subset_allow_zero A.support J A.mass row
    hA A.total hrow0 hrow1 hgain'
  refine ⟨S,hSA,entropy_half_mass_cardinality A.support S A.mass hSA A.nonneg A.total hwS d hlower,?_⟩
  have hv (γ : Γ) := large_mode_gives_shifted_phase Y.support Y.mass (nu γ) eps he1 Y.total (hSpec γ)
  choose v hvunit hvlarge using hv
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
  refine bohr_of_shift_overlap J nu a b eps he0 (row a) (row b) (fun γ z => unitMode (nu γ) z) v
    (hrow0 a (hSA ha)) (hrow0 b (hSA hb)) (hover a ha b hb) hvunit ?_ ?_
  · intro γ
    exact hvlarge γ a J (hcover a (hSA ha))
  · intro γ
    exact hvlarge γ b J (hcover b (hSA hb))

end GoldbachWork

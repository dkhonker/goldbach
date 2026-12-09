import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDifferenceKernel
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyMinimizer
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

def restrictMass (A : Finset ℤ) (X : IntegerLaw) : A→ℝ := fun x => X.mass x.val

def extendMass (A : Finset ℤ) (p : A→ℝ) (z : ℤ) : ℝ :=
  if h : z∈A then p ⟨z,h⟩ else 0

theorem sum_extendMass (A : Finset ℤ) (p : A→ℝ) :
    ∑ z∈A, extendMass A p z = ∑ z : A, p z := by
  rw [← Finset.sum_attach]
  have hS : A.attach=(Finset.univ : Finset A) := by ext i; simp
  rw [hS]
  exact Finset.sum_congr rfl fun i _ => by simp [extendMass,i.property]

theorem restrictMass_simplex (A : Finset ℤ) (X : IntegerLaw) (hX : X.support=A) :
    restrictMass A X ∈ stdSimplex ℝ A := by
  refine ⟨fun i => X.nonneg i (hX ▸ i.property),?_⟩
  have h : (∑ i : A, restrictMass A X i) = ∑ i∈A, X.mass i := by
    have ha : A.attach=(Finset.univ : Finset A) := by ext i; simp
    rw [←ha]
    change (∑ i∈A.attach, X.mass i.val) = ∑ i∈A, X.mass i
    exact Finset.sum_attach _ _
  rw [h,← hX,X.total]

noncomputable def lawOfSimplex (A : Finset ℤ) (p : A→ℝ) (hp : p∈stdSimplex ℝ A) : IntegerLaw where
  support := A
  mass := extendMass A p
  nonneg := fun i hi => by simpa [extendMass,hi] using hp.1 ⟨i,hi⟩
  total := (sum_extendMass A p).trans hp.2

theorem restrict_lawOfSimplex (A : Finset ℤ) (p : A→ℝ) (hp : p∈stdSimplex ℝ A) :
    restrictMass A (lawOfSimplex A p hp)=p := by
  funext i
  simp [restrictMass,lawOfSimplex,extendMass,i.property]

theorem atPoint_on_support (A : Finset ℤ) (X : IntegerLaw) (hX : X.support=A) :
    X.atPoint=extendMass A (restrictMass A X) := by
  funext z
  simp [atPoint,extendMass,restrictMass,hX]

noncomputable def differenceOnA (A : Finset ℤ) (p q : A→ℝ) : ℝ :=
  (∑ z∈A-A, Real.negMulLog (∑ a∈A, extendMass A p a*extendMass A q (a-z))) -
    ((∑ a∈A, Real.negMulLog (extendMass A p a))+
      (∑ a∈A, Real.negMulLog (extendMass A q a)))/2

theorem continuous_extendMass (A : Finset ℤ) (z : ℤ) :
    Continuous (fun p : A→ℝ => extendMass A p z) := by
  by_cases h : z∈A
  · simpa [extendMass,h] using (continuous_apply (⟨z,h⟩:A) : Continuous fun p : A→ℝ => p ⟨z,h⟩)
  · simpa [extendMass,h] using (continuous_const : Continuous fun _ : A→ℝ => (0:ℝ))

theorem continuous_differenceOnA (A : Finset ℤ) :
    Continuous (fun pq : (A→ℝ)×(A→ℝ) => differenceOnA A pq.1 pq.2) := by
  unfold differenceOnA
  have hp (z : ℤ) : Continuous fun pq : (A→ℝ)×(A→ℝ) => extendMass A pq.1 z :=
    (continuous_extendMass A z).comp continuous_fst
  have hq (z : ℤ) : Continuous fun pq : (A→ℝ)×(A→ℝ) => extendMass A pq.2 z :=
    (continuous_extendMass A z).comp continuous_snd
  exact (continuous_finsetSum _ (fun z _ => Real.continuous_negMulLog.comp
    (continuous_finsetSum _ (fun i _ => (hp i).mul (hq (i-z)))))).sub
    (((continuous_finsetSum _ (fun i _ => Real.continuous_negMulLog.comp (hp i))).add
      (continuous_finsetSum _ (fun i _ => Real.continuous_negMulLog.comp (hq i)))).div_const 2)

private theorem difference_support (X Y : IntegerLaw) :
    (X.convolve Y.reflect).support=X.support-Y.support := by
  rw [convolve_support, sub_eq_add_neg]
  congr 1

theorem distance_as_chart (A : Finset ℤ) (X Y : IntegerLaw)
    (hX : X.support=A) (hY : Y.support=A) :
    X.distance Y=differenceOnA A (restrictMass A X) (restrictMass A Y) := by
  unfold distance differenceOnA entropy
  rw [difference_support,hX,hY]
  have hmain :
      (∑ z∈A-A, Real.negMulLog ((X.convolve Y.reflect).mass z)) =
      ∑ z∈A-A, Real.negMulLog (∑ a∈A, extendMass A (restrictMass A X) a*extendMass A (restrictMass A Y) (a-z)) := by
    apply Finset.sum_congr rfl
    intro z _
    rw [difference_mass_left,hX,atPoint_on_support A Y hY]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    simp [extendMass,restrictMass,ha]
  have hat (Z : IntegerLaw) :
      (∑ a∈A, Real.negMulLog (Z.mass a)) =
        ∑ a∈A, Real.negMulLog (extendMass A (restrictMass A Z) a) :=
    Finset.sum_congr rfl fun a ha => by simp [extendMass,restrictMass,ha]
  rw [hmain,hat X,hat Y]

/-- The entropy variational problem obtains a minimum among the integer
laws supported on the fixed finite carrier A. -/
theorem integer_law_penalty_minimizer (A : Finset ℤ) (hA : A.Nonempty) (lambda : ℝ) :
    let U := uniform A hA
    ∃ X Y : IntegerLaw, X.support=A ∧ Y.support=A ∧
      ∀ P Q : IntegerLaw, P.support=A → Q.support=A →
        X.distance Y + lambda*(X.distance U+Y.distance U) ≤
          P.distance Q + lambda*(P.distance U+Q.distance U) := by
  intro U
  let S := stdSimplex ℝ A
  have hU : U.support=A := rfl
  let u := restrictMass A U
  have hu : u∈S := restrictMass_simplex A U hU
  obtain ⟨pq,hpq,hmin⟩ := compact_penalized_minimizer S (isCompact_stdSimplex ℝ A) u hu
    (fun pq => differenceOnA A pq.1 pq.2) (continuous_differenceOnA A) lambda
  let X := lawOfSimplex A pq.1 hpq.1
  let Y := lawOfSimplex A pq.2 hpq.2
  have hX : X.support=A := rfl
  have hY : Y.support=A := rfl
  have hx : restrictMass A X=pq.1 := restrict_lawOfSimplex A pq.1 hpq.1
  have hy : restrictMass A Y=pq.2 := restrict_lawOfSimplex A pq.2 hpq.2
  refine ⟨X,Y,hX,hY,?_⟩
  intro P Q hP hQ
  have hh := hmin (show (restrictMass A P,restrictMass A Q)∈S ×ˢ S from
    ⟨restrictMass_simplex A P hP,restrictMass_simplex A Q hQ⟩)
  rw [distance_as_chart A X Y hX hY,distance_as_chart A X U hX hU,
    distance_as_chart A Y U hY hU,distance_as_chart A P Q hP hQ,
    distance_as_chart A P U hP hU,distance_as_chart A Q U hQ hU,hx,hy]
  exact hh

end IntegerLaw
end GoldbachWork

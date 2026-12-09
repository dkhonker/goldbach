import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.DistanceRecurrence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyPenaltyMix
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDoubling
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

private theorem pairWeight_expect_left (S T : IntegerLaw) (f : ℤ→ℝ) :
    (∑ st∈S.support ×ˢ T.support, pairWeight S T st*f st.1) =
      ∑ s∈S.support, S.mass s*f s := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = (S.mass s*f s)*(∑ t∈T.support, T.mass t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by unfold pairWeight; ring)
    _ = _ := by rw [T.total,mul_one]

private theorem pairWeight_expect_right (S T : IntegerLaw) (f : ℤ→ℝ) :
    (∑ st∈S.support ×ˢ T.support, pairWeight S T st*f st.2) =
      ∑ t∈T.support, T.mass t*f t := by
  rw [Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = (T.mass t*f t)*(∑ s∈S.support, S.mass s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by unfold pairWeight; ring)
    _ = _ := by rw [S.total,mul_one]

/-- Single step of the minimizing entropic-distance recurrence. The right
side contains exactly half the two increments, with the factor lambda. -/
theorem variational_distance_step (X Y U P Q : IntegerLaw) (A : Finset ℤ)
    (hX : X.support=A) (hY : Y.support=A) (lambda : ℝ) (hl : 0≤lambda)
    (hmin : ∀ Z W : IntegerLaw, Z.support=A → W.support=A →
      X.distance Y+lambda*(X.distance U+Y.distance U)≤
        Z.distance W+lambda*(Z.distance U+W.distance U)) :
    (X.convolve P).distance (Y.convolve Q)≤P.distance Q+(lambda/2)*
      (((X.convolve P).entropy-P.entropy)+((Y.convolve Q).entropy-Q.entropy)) := by
  let S := X.convolve P
  let T := Y.convolve Q
  let ST := S.support ×ˢ T.support
  let w := pairWeight S T
  let dx (st : ℤ×ℤ) := (X.conditionalLaw P st.1).distance U
  let dy (st : ℤ×ℤ) := (Y.conditionalLaw Q st.2).distance U
  let dist (st : ℤ×ℤ) := (X.conditionalLaw P st.1).distance (Y.conditionalLaw Q st.2)
  let gain := (S.entropy-P.entropy)+(T.entropy-Q.entropy)
  have hw : ∀ st∈ST, 0≤w st := by
    intro st hst
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    exact mul_nonneg (S.nonneg _ hs) (T.nonneg _ ht)
  have hmin' : ∀ st∈ST, X.distance Y + lambda*(X.distance U+Y.distance U) ≤
      dist st + lambda*(dx st+dy st) :=
    fun st _ => hmin _ _ hX hY
  have hp : (∑ st∈ST, w st*(dx st+dy st)) ≤
      (X.distance U+Y.distance U)+gain/2 := by
    simp only [mul_add,Finset.sum_add_distrib]
    have hx := conditional_penalty_rise X P U
    have hy := conditional_penalty_rise Y Q U
    have hL := pairWeight_expect_left S T (fun s => (X.conditionalLaw P s).distance U)
    have hR := pairWeight_expect_right S T (fun t => (Y.conditionalLaw Q t).distance U)
    change (∑ st∈ST, w st*dx st) = ∑ s∈S.support, S.mass s*(X.conditionalLaw P s).distance U at hL
    change (∑ st∈ST, w st*dy st) = ∑ t∈T.support, T.mass t*(Y.conditionalLaw Q t).distance U at hR
    rw [hL,hR]
    dsimp [gain,S,T]
    linarith only [hx,hy]
  have hlow := minimum_average_distance_lower ST w dist (fun st => dx st+dy st) (X.distance Y)
    (X.distance U+Y.distance U) lambda (gain/2) hw (pairWeight_total S T) hl hmin' hp
  have hchain := conditioned_distance_chain X Y P Q
  change X.distance Y-lambda*(gain/2)≤conditionedDistance X Y P Q at hlow
  dsimp only [gain,S,T] at hlow
  linarith only [hchain,hlow]

/-- Positive powers start with X itself, so (78) telescopes from n=1
without using a point-mass representative for the first summand. -/
noncomputable def posPower (X : IntegerLaw) : ℕ→IntegerLaw
  | 0 => X
  | n+1 => (posPower X n).convolve X

noncomputable def posGrowth (X Y : IntegerLaw) (n : ℕ) : ℝ :=
  (X.posPower n).entropy-X.entropy+((Y.posPower n).entropy-Y.entropy)

theorem variational_distance_telescope (X Y U : IntegerLaw) (A : Finset ℤ)
    (hX : X.support=A) (hY : Y.support=A) (lambda : ℝ) (hl : 0≤lambda)
    (hmin : ∀ Z W : IntegerLaw, Z.support=A → W.support=A →
      X.distance Y+lambda*(X.distance U+Y.distance U)≤
        Z.distance W+lambda*(Z.distance U+W.distance U))
    (n : ℕ) :
    (X.posPower n).distance (Y.posPower n)≤X.distance Y+(lambda/2)*X.posGrowth Y n := by
  induction n with
  | zero => simp [posPower,posGrowth]
  | succ n ih =>
      have h := variational_distance_step X Y U (X.posPower n) (Y.posPower n) A hX hY lambda hl hmin
      rw [convolve_comm X (X.posPower n),convolve_comm Y (Y.posPower n)] at h
      change (X.posPower (n+1)).distance (Y.posPower (n+1)) ≤
        (X.posPower n).distance (Y.posPower n) + (lambda/2)*
          (((X.posPower (n+1)).entropy-(X.posPower n).entropy)+
            ((Y.posPower (n+1)).entropy-(Y.posPower n).entropy)) at h
      unfold posGrowth at ih ⊢
      linarith only [ih,h]

end IntegerLaw
end GoldbachWork

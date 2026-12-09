import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SmoothedBohrCover
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SmoothingDampingParameters
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SmoothingPowerLaws
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyInitialBounds
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyIncrementMean
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LinearRankScale
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

private theorem posPower_entropy_eq_power (X : IntegerLaw) (j : ℕ) :
    (X.posPower j).entropy=(X.power (j+1)).entropy :=
  entropy_of_same_fourier _ _ (posPower_support_power X j) (fun t => by
    rw [posPower_fourier,power_fourier])

/-- The low-rank convex covering theorem at any sufficiently large
entropy scale D. Both entropy hypotheses of the smoothed-cover theorem
are discharged here by the actual penalized minimizer. -/
theorem entropy_convex_cover_largeD
    (A : Finset ℤ) (hA : A.Nonempty) (K D : ℝ)
    (hK : 1≤K) (hD : (10:ℝ)^50≤D) (hKD : Real.log K≤D)
    (hAA : ((A+A).card:ℝ)≤K*(A.card:ℝ)) :
    let d := 400*D
    ∃ Q F : Finset ℤ, (Q.card:ℝ)≤4*(A.card:ℝ)*Real.exp (21*d*Real.log d) ∧
      A⊆F+Q ∧ (F.card:ℝ)≤4*K*Real.exp (60*d*Real.log d) ∧
      ∃ s : ℕ, (s:ℝ)≤400*d ∧ ∃ C : Set (Fin s→ℝ), ∃ phi : (Fin s→ℤ)→+ℤ,
        C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ (∀ x∈C, -x∈C) ∧
        (∀ q∈Q, ∃ x : Fin s→ℤ, (fun i => (x i:ℝ))∈C ∧ phi x=q) ∧
        (∀ x : Fin s→ℤ, (fun i => (x i:ℝ))∈C → phi x∈Q) := by
  classical
  intro d
  have hD0 : 0<D := (by positivity : (0:ℝ)<10^50).trans_le hD
  have hlogD : 1≤Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_one_lt_three.le.trans
      (by norm_num : (3:ℝ)≤10^50)).trans hD)
  have hd0 : 0<d := by dsimp [d]; positivity
  have hdBig : (10:ℝ)^48≤d := by
    have hh := (by norm_num : (10:ℝ)^48≤10^50).trans hD
    dsimp [d]
    linarith only [hh,hD0]
  have hd1 : 1<d := (by norm_num : (1:ℝ)<10^48).trans_le hdBig
  have hD_le : D≤d := by dsimp [d]; linarith only [hD0]
  have hlogd : 1≤Real.log d := hlogD.trans (Real.log_le_log hD0 hD_le)
  have hdlog : 1≤d*Real.log d := one_le_mul_of_one_le_of_one_le hd1.le hlogd
  let lambda := 1/(2000*Real.log D)
  have hl0 : 0<lambda := by dsimp [lambda]; positivity
  have hl4 : lambda≤1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hlogD]
  let U := uniform A hA
  obtain ⟨X,Y,hX,hY,hmin⟩ := integer_law_penalty_minimizer A hA lambda
  have hUU : U.distance U≤2*D := by
    have h := uniform_distance_le_two_log_doubling A hA K hK hAA
    linarith only [h,hKD]
  have htest : X.distance Y+lambda*(X.distance U+Y.distance U)≤(1+2*lambda)*U.distance U := by
    have h := hmin U U rfl rfl
    change X.distance Y+lambda*(X.distance U+Y.distance U)≤
      U.distance U+lambda*(U.distance U+U.distance U) at h
    nlinarith only [h]
  obtain ⟨hb,hp⟩ := initial_distance_bounds X Y U lambda D hl0 hl4 hD0.le hUU htest
  have hXU : X.distance U≤15*d*Real.log d := by
    have he : 3*D/lambda=15*d*Real.log D := by dsimp [lambda,d]; field_simp <;> ring
    rw [he] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hD0 hD_le) (by positivity))
  have hXa : Real.log (A.card:ℝ)-2*(15*d*Real.log d)≤X.entropy := by
    have h := entropy_lower_from_uniform_distance X A hA
    linarith only [h,hXU]
  have growth (n : ℕ) (hn : 1≤n) (hnD : (n:ℝ)≤D^8) :
      (X.posPower (n-1)).entropy-X.entropy≤d*Real.log (n:ℝ) :=
    variational_entropy_growth A X Y U hX hY D hD0 hlogD hb hmin n hn hnD
  let ell := ⌈100*d*Real.log d⌉₊
  let m := ⌈d^4⌉₊
  let r := ⌈400*d⌉₊
  obtain ⟨hell,hm,hellD,hcut,hmD,hlogm⟩ := smoothing_counts D hD
  obtain ⟨k,hglo,hghi⟩ := choose_fourth_root_radix d hd1
  let g : ℝ := (2:ℝ)^k
  let eps := 1/(100*g*((r:ℝ)+2))
  obtain ⟨he0,he8,he1,hwidth,hdamp⟩ := narrow_width_and_damping d g hdBig hglo hghi
  let Y0 := X.posPower (ell-1)
  have heqH (n : ℕ) (hn : 1≤n) : (X.posPower (n-1)).entropy=(X.power n).entropy := by
    have h := posPower_entropy_eq_power X (n-1)
    rwa [show n-1+1=n by omega] at h
  let H (n : ℕ) := (X.posPower (n-1)).entropy
  have hdec : Antitone (fun n => H (n+2)-H (n+1)) := by
    intro i j hij
    change (X.posPower (j+2-1)).entropy-(X.posPower (j+1-1)).entropy ≤
      (X.posPower (i+2-1)).entropy-(X.posPower (i+1-1)).entropy
    rw [heqH _ (by omega),heqH _ (by omega),heqH _ (by omega),heqH _ (by omega)]
    exact entropy_power_increments_antitone X hij
  have hH1 : H 1=X.entropy := rfl
  have hellD' : ((ell+1:ℕ):ℝ)≤D^8 := by exact_mod_cast hellD
  have hGrow := growth (ell+1) (by omega) hellD'
  have hGain : (Y0.convolve X).entropy-Y0.entropy≤1/32 := by
    have h : H (ell+1)-H 1≤d*Real.log ((ell:ℝ)+1) := by
      rw [hH1]
      simpa only [H,Nat.cast_add,Nat.cast_one] using hGrow
    have hc := entropy_smoothing_increment H ell hell hdec d h hcut
    change (X.posPower (ell+1-1)).entropy-Y0.entropy≤1/32 at hc
    rw [show ell+1-1=ell by omega] at hc
    change (X.posPower ((ell-1)+1)).entropy-Y0.entropy≤1/32
    rwa [Nat.sub_add_cancel (show 1≤ell from hell)]
  have hNA : (-A).Nonempty := hA.neg
  have hmc : ((m*ell:ℕ):ℝ)≤D^8 := by exact_mod_cast hmD
  have hGrow2 := growth (m*ell) (by exact Nat.mul_pos hm hell) hmc
  have hH : ((Y0.power m).convolve (uniform (-A) hNA)).entropy≤
      Real.log ((-A).card:ℝ)+21*d*Real.log d := by
    have hp' := posPower_mixed_upper X A hA hX.le (m*ell-1)
    have hh := mul_le_mul_of_nonneg_left hlogm hd0.le
    rw [Finset.card_neg,smoothed_law_entropy_eq X A hA hNA ell m hell hm]
    push_cast at hGrow2
    linarith only [hp',hXU,hGrow2,hh]
  have hpack : 16*Real.exp (21*d*Real.log d+4*(15*d*Real.log d)) < (((2:ℕ)^k)^r:ℝ) := by
    have h := linear_rank_radix_gap d g r hd1 hdlog hglo (Nat.le_ceil _)
    simpa only [show 21*d*Real.log d+4*(15*d*Real.log d)=81*d*Real.log d by ring,
      Nat.cast_pow,Nat.cast_ofNat,g] using h
  obtain ⟨V,F,hV,hcov,hF,s,hs,C,phi,hCert⟩ :=
    smoothed_entropy_convex_cover X Y0 (-A) hNA (by rw [Finset.card_neg,hX])
      K eps (15*d*Real.log d) (21*d*Real.log d) r k m (by linarith only [hK])
      (by rwa [hX]) X.nonneg
      he0 he1 he8 hGain (by rwa [hX]) hH hdamp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,g] using hwidth) hpack
  refine ⟨V,F,?_,?_,?_,s,?_,C,phi,hCert⟩
  · simpa only [hX] using hV
  · simpa only [hX] using hcov
  · simpa only [show 4*(15*d*Real.log d)=60*d*Real.log d by ring] using hF
  · exact (Nat.lt_ceil.mp hs).le

end IntegerLaw
end GoldbachWork

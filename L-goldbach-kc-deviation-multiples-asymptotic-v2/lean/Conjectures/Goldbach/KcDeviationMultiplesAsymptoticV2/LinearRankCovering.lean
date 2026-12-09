import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyLowRankLargeD
namespace GoldbachWork
open scoped Pointwise

/-- The exact linear-rank covering property used by Proposition 18. -/
def linearRankCoveringInput (C : ℝ) : Prop :=
  ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 1≤K →
    ((A+A).card:ℝ)≤K*(A.card:ℝ) →
    let w := Real.log (2*K)
    let y := w*Real.log (2+w)
    ∃ Q F : Finset ℤ, (Q.card:ℝ)≤Real.exp (C*y)*(A.card:ℝ) ∧
      A⊆F+Q ∧ (F.card:ℝ)≤Real.exp (C*y) ∧
      ∃ r : ℕ, (r:ℝ)≤C*w ∧ ∃ B : Set (Fin r→ℝ), ∃ φ : (Fin r→ℤ) →+ ℤ,
        B.Nonempty ∧ IsCompact B ∧ Convex ℝ B ∧ (∀ x∈B, -x∈B) ∧
        (∀ q∈Q, ∃ x : Fin r→ℤ, (fun i => (x i:ℝ))∈B ∧ φ x=q) ∧
        (∀ x : Fin r→ℤ, (fun i => (x i:ℝ))∈B → φ x∈Q)

/-- Lemma 15 with absolute constants: covering number and relative size
are exp(O(w log(2+w))), while the rank depends linearly on w=log(2K). -/
theorem linear_rank_covering :
    ∃ C : ℝ, 1≤C ∧ linearRankCoveringInput C := by
  let D0 : ℝ := 10^50
  let C0 := 400*(2*D0+1)
  let C1 := C0*(2*Real.log C0+1)
  let C := 400*C1
  have hC0 : 1≤C0 := by dsimp [C0,D0]; norm_num
  have hC00 : 0<C0 := zero_lt_one.trans_le hC0
  have hLC0 : 0≤Real.log C0 := Real.log_nonneg hC0
  have hC1 : C0≤C1 := by
    change C0≤C0*(2*Real.log C0+1)
    nlinarith only [mul_nonneg hC00.le hLC0]
  have hC10 : 0<C1 := hC00.trans_le hC1
  refine ⟨C,by dsimp [C]; linarith only [hC0,hC1],?_⟩
  intro A K hA hK hAA
  let w := Real.log (2*K)
  let y := w*Real.log (2+w)
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hlog2Lower : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [one_div,Real.log_inv] at h
    linarith only [h]
  have hlog2Upper : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [h]
  have hw2 : Real.log 2≤w := Real.log_le_log (by norm_num)
    (by linarith only [hK] : (2:ℝ)≤2*K)
  have hw : (1:ℝ)/2≤w := hlog2Lower.trans hw2
  have hw0 : 0<w := by linarith only [hw]
  have hZ : Real.log 2≤Real.log (2+w) := Real.log_le_log (by norm_num) (by linarith only [hw])
  have hZ0 : 0<Real.log (2+w) := by linarith only [hlog2Lower,hZ]
  have hY : 0≤y := mul_nonneg hw0.le hZ0.le
  let D := D0+w
  let d := 400*D
  have hD : (10:ℝ)^50≤D := by dsimp [D,D0]; linarith only [hw]
  have hKlog : Real.log K≤D := by
    have hw' : w=Real.log 2+Real.log K := Real.log_mul (by norm_num) hK0.ne'
    dsimp [D,D0]
    linarith only [hw',hlog2Lower]
  obtain ⟨Q,F,hQ,hcov,hF,r,hr,B,φ,hB⟩ := IntegerLaw.entropy_convex_cover_largeD A hA K D hK hD hKlog hAA
  have hd : 1<d := by dsimp [d]; norm_num at hD; linarith only [hD]
  have hd0 : 0<d := zero_lt_one.trans hd
  have hwD : w≤d := by dsimp [d,D,D0]; norm_num; linarith only [hw]
  have hlogd : 1≤Real.log d := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have h := Real.exp_one_lt_three.le
    dsimp [d]
    linarith only [h,hD]
  have hdc : d≤C0*w := by
    dsimp [d,D,C0,D0]
    have hh := mul_le_mul_of_nonneg_right hw (show (0:ℝ)≤2*10^50 by positivity)
    nlinarith only [hh]
  have hlogdc := Real.log_le_log hd0 hdc
  rw [Real.log_mul hC00.ne' hw0.ne'] at hlogdc
  have hlogw := Real.log_le_log hw0 (by linarith : w≤2+w)
  have hL : Real.log d≤(2*Real.log C0+1)*Real.log (2+w) := by
    have hh := mul_le_mul_of_nonneg_left (hlog2Lower.trans hZ) (by positivity : 0≤2*Real.log C0)
    have hlc : Real.log C0≤2*Real.log C0*Real.log (2+w) := by
      convert hh using 1 <;> ring
    calc
      _ ≤ Real.log C0+Real.log w := hlogdc
      _ ≤ 2*Real.log C0*Real.log (2+w)+Real.log (2+w) := add_le_add hlc hlogw
      _ = _ := by ring
  have hf : d*Real.log d≤C1*y := by
    have hh := mul_le_mul hdc hL (by linarith only [hlogd]) (by positivity : 0≤C0*w)
    dsimp [C1,y]
    convert hh using 1 <;> ring
  have hf1 : 1≤d*Real.log d := one_le_mul_of_one_le_of_one_le hd.le hlogd
  have hT1 : (4:ℝ)*Real.exp (21*d*Real.log d)≤Real.exp (C*y) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    have h4 : Real.log 4=2*Real.log 2 := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
      norm_num
    rw [h4]
    dsimp [C]
    linarith only [hlog2Upper,hf,hf1]
  have hT2 : 4*K*Real.exp (60*d*Real.log d)≤Real.exp (C*y) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_mul (by positivity : (4:ℝ)*K≠0) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    have h4 : Real.log (4*K)=Real.log 2+w := by
      rw [show 4*K=(2:ℝ)*(2*K) by ring,Real.log_mul (by norm_num) (by positivity)]
    have hwf : w≤d*Real.log d :=
      hwD.trans (by simpa using mul_le_mul_of_nonneg_left hlogd hd0.le)
    rw [h4]
    dsimp [C]
    linarith only [hlog2Upper,hwf,hf,hf1]
  refine ⟨Q,F,?_,hcov,hF.trans hT2,r,?_,B,φ,hB⟩
  · exact hQ.trans (by
      rw [mul_comm (4*(A.card:ℝ)) _]
      calc
        _ = (4*Real.exp (21*d*Real.log d))*(A.card:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg _))
  · have hdc' := hdc.trans (mul_le_mul_of_nonneg_right hC1 hw0.le)
    dsimp [C]
    linarith only [hr,hdc']

end GoldbachWork

import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.AppCIncidence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LargeNWindow
namespace GoldbachWork
open Filter KcFifthLog

/-- The large-parameter requirement is a genuine eventual bound, not a
new assumption about the Goldbach problem. -/
theorem eventually_baseGain_ge (T : ℝ) (hT : 0≤T) :
    ∀ᶠ lam : ℝ in atTop, T≤baseGain lam := by
  have hε : 0<1/(1+T^2) := by positivity
  have hsmall := Real.isLittleO_log_id_atTop.bound hε
  filter_upwards [hsmall,eventually_gt_atTop (1:ℝ)] with lam h hlam_large
  have hlam_pos : 0<lam := by linarith only [hlam_large]
  have hlog := Real.log_pos hlam_large
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_pos hlog,abs_of_pos hlam_pos,one_div,mul_comm _ lam,←div_eq_mul_inv] at h
  have hnum := (le_div_iff₀ (show 0<1+T^2 by positivity)).1 h
  have hdiv : 1+T^2 ≤ lam/Real.log lam := (le_div_iff₀ hlog).2 (by
    simpa only [mul_comm (1+T^2)] using hnum)
  change T≤Real.sqrt (lam/Real.log lam)
  rw [←Real.sqrt_sq hT]
  exact Real.sqrt_le_sqrt (by linarith only [hdiv])

theorem two_signed_appC_of_signed_moment {D : ℕ→ℝ} (C : ℝ) (hC : 1≤C)
    (hMoment : signedMomentInput D C) : twoSignedAppC D := by
  classical
  obtain ⟨Ccv,hCcv,hCover⟩ := linear_rank_covering
  let M : ℝ := 10000000*Ccv
  let C1 : ℝ := 18+8*Real.log C+10*M
  let T0 : ℝ := 15*M*C1
  let η := 1/(12*(1+T0))
  let C0 := 3+2*Real.log C
  let a := η/(8*C0)
  have hM : 1≤M := by dsimp only [M]; linarith only [hCcv]
  have hM0 : 0≤M := by linarith only [hM]
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have hC1 : 0≤C1 := by dsimp only [C1]; positivity
  have hT0 : 0≤T0 := by dsimp only [T0]; positivity
  have hη : 0<η := by dsimp only [η]; positivity
  have hη12 : η≤1/12 := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hT0])
  have hη6 : η≤1/6 := hη12.trans (by norm_num)
  have hac : 0<a := by dsimp only [a,C0]; positivity
  have hηConst : 15*M*C1*η^2≤1/12 := by
    change T0*η^2≤1/12
    have h1 : T0*η≤1/12 := by
      dsimp only [η]
      rw [mul_one_div]
      apply (div_le_iff₀ (show 0<12*(1+T0) by positivity)).2
      linarith
    calc
      _ ≤ T0*η := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_le_mul_of_nonneg_right (show η≤1 by linarith only [hη12]) hη.le]) hT0
      _ ≤ _ := h1
  let T := max (1/η) (36*M*η)
  have hT : 0≤T := (by positivity : 0≤1/η).trans (le_max_left _ _)
  obtain ⟨base0,hbase0⟩ := eventually_atTop.1 (eventually_baseGain_ge T hT)
  let base := max (2^10:ℝ) base0
  refine ⟨η,a,base,hη,hac,le_max_left _ _,?_⟩
  intro N P θ hN3 hAP hspan hbase hθ hθ1
  intro lam U hUa
  let S := baseGain lam
  let R := η*S
  let x := a*S/U
  let J := ⌊Real.log (8*x)/Real.log 2⌋₊
  let A := R*(J:ℝ)
  let L := Real.log (3*(N:ℝ))
  have hlam1024 : (2:ℝ)^10≤lam := (le_max_left _ _).trans hbase
  have hN : 9≤N := long_window_forces_N_ge_nine N P hspan hlam1024
  have hN' : (9:ℝ)≤N := by exact_mod_cast hN
  have h4 : 4≤lam := by
    norm_num at hlam1024
    linarith only [hlam1024]
  have hlam0 : 0<lam := by linarith only [h4]
  have hell : 1≤Real.log lam := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith only [h4]))
  have hell0 : 0<Real.log lam := by linarith only [hell]
  have hS0 : 0<S := Real.sqrt_pos.mpr (div_pos hlam0 hell0)
  have hR0 : 0<R := mul_pos hη hS0
  have hSB : T≤S := hbase0 lam ((le_max_right _ _).trans hbase)
  have hR1 : 1≤R := by
    have hSB' : 1/η≤S := (le_max_left _ _).trans hSB
    have hh := (div_le_iff₀ hη).1 hSB'
    simpa only [R,mul_comm] using hh
  have hL1 : 1≤L := by
    change 1≤Real.log (3*(N:ℝ))
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith only [hN']))
  have hL0 : 0<L := by linarith only [hL1]
  have hUL0 : 0≤Real.log L+Real.log (1/θ) := add_nonneg (Real.log_nonneg hL1)
    (Real.log_nonneg ((le_div_iff₀ hθ).2 (by simpa using hθ1)))
  have huEq : U=1+(Real.log L+Real.log (1/θ)) := by
    change (1+Real.log L)+Real.log (1/θ)=_
    ring
  have hU1 : 1≤U := by linarith only [huEq,hUL0]
  have hUL : Real.log L+Real.log (1/θ)≤U := by linarith only [huEq]
  have hx : 1≤x := (one_le_div (by linarith only [hU1] : 0<U)).2 hUa
  have H := appC_dyadic_parameters lam η U C L θ h4 hell hη hη6 hC hL1 hθ hθ1 hUL hU1 hx
  obtain ⟨hJ,hAR,hAell,hAsmall,hUell,hGuard,hAX,hSq,hzBound⟩ := H
  change 3≤J at hJ
  change R≤A at hAR
  change A≤η*S*Real.log lam at hAell
  change A≤lam/6 at hAsmall
  change U≤η*S*Real.log lam at hUell
  change Real.log L + ((2:ℝ)^J)*(2*Real.log C+2*Real.log L+2*Real.log (1/θ))≤R at hGuard
  change appCGain lam a U η≤A at hAX
  change S^2*Real.log lam=lam at hSq
  have hA0 : 0≤A := hR0.le.trans hAR
  have hlarge : 3*M*η*S*Real.log lam≤lam/12 := by
    have hh : 36*M*η≤S := (le_max_right _ _).trans hSB
    have hp := mul_le_mul_of_nonneg_right hh (mul_nonneg hS0.le hell0.le)
    nlinarith only [hp,hSq]
  have hP2 : 2≤P.card := by
    by_contra! hh
    have h01 : P.card=0 ∨ P.card=1 := by omega
    rcases h01 with he|he
    all_goals
      change 0<Real.log (P.card:ℝ) at hlam0
      rw [he] at hlam0
      simpa using hlam0
  have hm : (0:ℝ)<P.card := Nat.cast_pos.mpr (by omega)
  have oneSign (sgn : ℝ) (hs : sgn=1 ∨ sgn=-1) :
      ((signedDeviators P D θ sgn).card:ℝ) <
        Real.sqrt (P.card:ℝ)*Real.exp (-appCGain lam a U η) := by
    by_contra! hViol
    let B := signedDeviators P D θ sgn
    let Z := B.map natToIntEmbedding
    let b : ℝ := B.card
    let Pi := tupleMoment Z
    have hBig : Real.sqrt (P.card:ℝ)*Real.exp (-A)≤b :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hAX]))
        (Real.sqrt_nonneg _)).trans hViol
    have hb : 0<b := (mul_pos (Real.sqrt_pos.mpr hm) (Real.exp_pos _)).trans_le hBig
    have hB : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hb)
    have hZ : Z.Nonempty := hB.map
    have hbZ : (Z.card:ℝ)=b := by simp [Z,b]
    have hPow : 2≤(2:ℕ)^J :=
      (by norm_num : (2:ℕ)≤2^1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hMom := hMoment N P B sgn θ (2^J) hN hAP hP2 hspan hs hθ hθ1 hPow hB subset_rfl
    push_cast at hMom
    have hpos := tupleMoment_pos hZ
    have hEnd := log_energy_budget b (P.card:ℝ) C θ L ((2:ℝ)^J) (Pi (2^J)) A R
      hb hm (zero_lt_one.trans_le hC) hθ hL0 (hpos _) hBig hMom hGuard
    have hEnd' : -(2*R*(J:ℝ))≤Real.log (b*Pi (2^J)) := by
      change R≤R*(J:ℝ) at hAR
      change -(R*(J:ℝ)+R)≤_ at hEnd
      nlinarith only [hAR,hEnd]
    have hPi1 : Pi 1=1/b := by
      change tupleMoment Z 1=1/b
      rw [tupleMoment_one hZ,hbZ]
    obtain ⟨i,hi,hj,hK,hz,hprod,hmax⟩ := choose_small_doubling_from_dyadic_energy Pi b R J
      hb hR0 (by omega) hpos (tupleMoment_antitone hZ) hPi1 hEnd'
    let j := (2:ℕ)^i
    let K := Pi j / Pi (2*j)
    let z := Real.log (2*K)
    let y := z*Real.log (2+z)
    have hK' : 1≤K := hK
    have henergy : Pi j/K≤Pi (2*j) := by
      change Pi j/(Pi j/Pi (2*j))≤Pi (2*j)
      rw [div_div_eq_mul_div]
      exact (mul_div_cancel_left₀ _ (hpos _).ne').le
    have hprod' : Real.exp (-2*A)≤(Z.card:ℝ)*Pi j := by
      rw [hbZ]
      have he : -(2*R*(J:ℝ))=(-2*A) := by dsimp only [A]; ring
      exact he ▸ hprod
    obtain ⟨Q,B',u,r,T,φ,hQ,hB',hsub,htr,hSize,hDense,hr,hconv,hsym,hfrom,hto⟩ :=
      concentrated_convex_cover Ccv hCcv hCover Z hZ j hj K A hK' henergy hprod'
    rw [hbZ] at hSize
    obtain ⟨hz0,hzy,-⟩ := weighted_cover_scale K hK'
    have ⟨hz3,hy3⟩ := hzBound z hz0.le hR1 hz
    have hBW (n : ℕ) (hn : n∈B) : N≤n ∧ n≤2*N :=
      hspan n (Finset.mem_filter.mp hn).1
    have hDB (n : ℕ) (hn : n∈B) : Even n ∧ θ*(n:ℝ)<sgn*D n := by
      obtain ⟨_,he,hdev⟩ := Finset.mem_filter.mp hn
      exact ⟨he,by simpa only [mul_comm θ] using hdev⟩
    have hCount := appC_counting_inequality hC hMoment N hN B hB hBW sgn θ hs hθ hθ1 hDB
      L U M z y A rfl hU1 hUL hM hz0.le hzy hA0 Q B' u r T φ hQ hB' hsub htr
      hSize hDense hr hconv hsym hfrom hto
    have hLargeB := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hm) (Real.exp_pos _)) hBig
    rw [Real.log_mul (Real.sqrt_pos.mpr hm).ne' (Real.exp_pos _).ne',Real.log_sqrt hm.le,Real.log_exp] at hLargeB
    have hind : lam/3≤M*y+M*C1*z*(U+A+y) := by
      change lam/2 + -A≤Real.log b at hLargeB
      change Real.log b≤M*y+M*C1*z*(U+A+y) at hCount
      linarith only [hLargeB,hCount,hAsmall]
    have hzfinal : z≤3*η*S := by
      change z≤3*(η*S) at hz3
      nlinarith only [hz3]
    have hyfinal : y≤3*η*S*Real.log lam := by
      change y≤3*(η*S)*Real.log lam at hy3
      nlinarith only [hy3]
    exact appC_final_contradiction lam (Real.log lam) S η z U A y M M C1
      hlam0 hS0.le hell0.le hη.le hM0 hM0 hC1 hz0.le hzfinal hUell hAell hyfinal
      hSq hηConst hlarge hind
  exact ⟨oneSign 1 (Or.inl rfl),oneSign (-1) (Or.inr rfl)⟩

theorem two_signed_appC_reference [GoldbachWork.AnalyticInput] : twoSignedAppC referenceD := by
  obtain ⟨C,hC,hM⟩ := signed_normalized_moment_of_analytic
  exact two_signed_appC_of_signed_moment C hC hM

end GoldbachWork

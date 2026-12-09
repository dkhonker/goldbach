import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ConcentratedConvexCover
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.NaturalIncidenceProgression
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TranslateIncidence
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.AppCParameters

namespace GoldbachWork
open scoped Pointwise

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Geometric-to-analytic passage, including the single-point cover case.
The result supplies the quantitative inequality used in the final
Proposition 18 contradiction. -/
theorem appC_counting_inequality {D : ℕ→ℝ} {C : ℝ} (hC : 1≤C)
    (hMoment : signedMomentInput D C)
    (N : ℕ) (hN : 9≤N) (B : Finset ℕ) (hB : B.Nonempty)
    (hWB : ∀ n∈B, N≤n ∧ n≤2*N)
    (sign θ : ℝ) (hs : sign=1 ∨ sign=-1) (hθ : 0<θ) (hθ1 : θ≤1)
    (hDb : ∀ n∈B, Even n ∧ θ*(n:ℝ)<sign*D n)
    (L U M z y A : ℝ) (hL : L=Real.log (3*(N:ℝ)))
    (hU : 1≤U) (hUL : Real.log L+Real.log (1/θ)≤U)
    (hM : 1≤M) (hz : 0≤z) (hzy : z≤2*y) (hA : 0≤A)
    (Q B' : Finset ℤ) (x : ℤ) (r : ℕ) (T : Set (Fin r→ℝ)) (φ : IntLattice r →+ ℤ)
    (hQ : Q.Nonempty) (hB' : B'.Nonempty) (hsub : B'⊆B.map natToIntEmbedding)
    (htrans : ∀ b∈B', b-x∈Q)
    (hSize : (B.card:ℝ)*Real.exp (-(M*y))≤(Q.card:ℝ))
    (hDensity : Real.exp (-(2*A+M*y))≤(B'.card:ℝ)/(Q.card:ℝ))
    (hr : (r:ℝ)≤M*z) (hconv : Convex ℝ T) (hsym : ∀ v∈T, -v∈T)
    (hfrom : ∀ q∈Q, ∃ v : IntLattice r, latticeReal v∈T ∧ φ v=q)
    (hto : ∀ v : IntLattice r, latticeReal v∈T → φ v∈Q) :
    Real.log (B.card:ℝ) ≤ M*y + M*(18+8*Real.log C+10*M)*z*(U+A+y) := by
  classical
  let C1 := 18+8*Real.log C+10*M
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have hU0 : 0≤U := by linarith only [hU]
  have hM0 : 0≤M := by linarith only [hM]
  have hy : 0≤y := by linarith only [hz,hzy]
  have hC10 : 0≤C1 := by dsimp only [C1]; linarith only [hlogC,hM0]
  have hbc : (0:ℝ)<B.card := Nat.cast_pos.mpr hB.card_pos
  have hqc : (0:ℝ)<Q.card := Nat.cast_pos.mpr hQ.card_pos
  have hS := Real.log_le_log (mul_pos hbc (Real.exp_pos _)) hSize
  rw [Real.log_mul hbc.ne' (Real.exp_pos _).ne',Real.log_exp] at hS
  have hL1 : 1≤L := by
    rw [hL,←Real.log_exp 1]
    have hh : (9:ℝ)≤N := by exact_mod_cast hN
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith only [hh]))
  have hL0 : 0<L := by linarith only [hL1]
  have hlL : 0≤Real.log L := Real.log_nonneg hL1
  have hlθ : 0≤Real.log (1/θ) := Real.log_nonneg
    ((le_div_iff₀ hθ).2 (by simpa using hθ1))
  change Real.log (B.card:ℝ) ≤ M*y + M*C1*z*(U+A+y)
  have hqbound : Real.log (Q.card:ℝ)≤M*C1*z*(U+A+y) := by
    by_cases hq : 2≤Q.card
    · obtain ⟨I,a,d,hd,ht,hpow,hI,hIQ⟩ :=
        convex_image_long_arithmetic_progression Q hq T hconv φ hfrom hto
      obtain ⟨u,hu⟩ := translate_incidence_of_small_difference r B' I Q x hB'
        (Finset.card_pos.mp (by omega)) htrans hIQ
        (difference_card_of_convex_lattice_image Q T hconv hsym φ hfrom hto)
      let Ba : Finset ℕ := B.filter (fun (n : ℕ) => (n:ℤ)∈B'.filter (fun b => b-u∈I))
      have hBa : Ba.map natToIntEmbedding=B'.filter (fun b => b-u∈I) := by
        ext b
        constructor
        · intro hb
          obtain ⟨n,hn,hnb⟩ := Finset.mem_map.mp hb
          exact hnb ▸ (Finset.mem_filter.mp hn).2
        · intro hb
          obtain ⟨n,hn,hnb⟩ := Finset.mem_map.mp (hsub (Finset.mem_filter.mp hb).1)
          have hmem : (n:ℤ) ∈ B'.filter (fun b => b-u∈I) := by
            change (n:ℤ)=b at hnb
            rwa [hnb]
          exact Finset.mem_map.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,hmem⟩,hnb⟩
      have hBaline : Ba.map natToIntEmbedding⊆integerLine I.card (u+a) d := by
        intro b hb
        rw [hBa] at hb
        have hbI := (Finset.mem_filter.mp hb).2
        rw [hI] at hbI
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hbI
        apply Finset.mem_image.mpr
        exact ⟨i,hi,by omega⟩
      have hhi := signed_integer_line_incidence hC hMoment N I.card hN ht (u+a) d hd
        Ba hBaline sign θ hs hθ hθ1
        (fun n hn => hWB n (Finset.mem_filter.mp hn).1)
        (fun n hn => hDb n (Finset.mem_filter.mp hn).1)
      change (Ba.card:ℝ)≤C^4*(1/θ)^4*Real.sqrt (I.card:ℝ)*(Real.log (3*(N:ℝ)))^5 at hhi
      rw [←hL] at hhi
      have hBaCard : Ba.card=translateOverlap B' I u := by
        rw [← Finset.card_map (f := natToIntEmbedding) (s := Ba),hBa,translateOverlap]
      have hb'R : (0:ℝ)<B'.card := Nat.cast_pos.mpr hB'.card_pos
      have htR : (0:ℝ)<I.card := by exact_mod_cast (show I.card>0 by omega)
      have h4 : (4:ℝ)^r≤Real.exp (4*M*y) := by
        apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
        rw [Real.log_pow,Real.log_exp]
        have h4L : Real.log 4≤2 := by
          rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
          norm_num
          linarith only [log_two_le_one]
        have h1 := mul_le_mul_of_nonneg_left h4L (Nat.cast_nonneg r : (0:ℝ)≤r)
        have h2 := mul_le_mul_of_nonneg_left hzy hM0
        nlinarith only [h1,h2,hr]
      have hlower : (I.card:ℝ)*Real.exp (-(2*A+5*M*y))≤(Ba.card:ℝ) := by
        rw [hBaCard]
        calc
          _ = (I.card:ℝ)*Real.exp (-(2*A+M*y))/Real.exp (4*M*y) := by
            rw [show -(2*A+5*M*y)=-(2*A+M*y)+ -(4*M*y) by ring,Real.exp_add,Real.exp_neg (4*M*y),div_eq_mul_inv]
            ring
          _ ≤ (I.card:ℝ)*((B'.card:ℝ)/(Q.card:ℝ))/Real.exp (4*M*y) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDensity htR.le) (Real.exp_pos _).le
          _ ≤ (I.card:ℝ)*((B'.card:ℝ)/(Q.card:ℝ))/(4:ℝ)^r :=
            div_le_div_of_nonneg_left (mul_nonneg htR.le (div_nonneg hb'R.le hqc.le)) (pow_pos (by norm_num : (0:ℝ)<4) r) h4
          _ = (B'.card:ℝ)*(I.card:ℝ)/((4:ℝ)^r*(Q.card:ℝ)) := by ring
          _ ≤ _ := hu
      have hlog := Real.log_le_log (mul_pos htR (Real.exp_pos (-(2*A+5*M*y)))) (hlower.trans hhi)
      have hθp : 0<1/θ := by positivity
      have hCp : 0<C := zero_lt_one.trans_le hC
      have hC4 : C^4≠0 := pow_ne_zero _ hCp.ne'
      have hθ4 : (1/θ)^4≠0 := pow_ne_zero _ hθp.ne'
      have htSq : Real.sqrt (I.card:ℝ)≠0 := (Real.sqrt_pos.mpr htR).ne'
      rw [Real.log_mul htR.ne' (Real.exp_pos (-(2*A+5*M*y))).ne', Real.log_exp,
          Real.log_mul (mul_ne_zero (mul_ne_zero hC4 hθ4) htSq) (pow_ne_zero _ hL0.ne'),
          Real.log_mul (mul_ne_zero hC4 hθ4) htSq,Real.log_mul hC4 hθ4,
          Real.log_sqrt htR.le] at hlog
      simp only [Real.log_pow] at hlog
      have htlog : Real.log (I.card:ℝ)≤C1*(U+A+y) := by
        have hCU := mul_le_mul_of_nonneg_left hU (show 0≤8*Real.log C by positivity)
        have hMy := mul_nonneg hM0 hy
        dsimp only [C1]
        nlinarith only [hlog,hUL,hlθ,hlL,hCU,hA,hy,hU0,hlogC,hM0,
          mul_nonneg hM0 hA,mul_nonneg hM0 hU0,mul_nonneg hlogC hA,mul_nonneg hlogC hy,hMy]
      have hpow' : (Q.card:ℝ)≤(I.card:ℝ)^r := by exact_mod_cast hpow
      have hp := Real.log_le_log hqc hpow'
      rw [Real.log_pow] at hp
      calc
        _ ≤ (r:ℝ)*Real.log (I.card:ℝ) := hp
        _ ≤ (M*z)*(C1*(U+A+y)) :=
          mul_le_mul hr htlog (Real.log_nonneg (by exact_mod_cast (show 1≤I.card by omega))) (by positivity)
        _ = _ := by ring
    · have h1 : Q.card=1 := by have hh := hQ.card_pos; omega
      simp only [h1,Nat.cast_one,Real.log_one]
      positivity
  linarith only [hS,hqbound]

end GoldbachWork

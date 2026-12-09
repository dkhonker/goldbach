import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Algebra.InfiniteSum.Defs
namespace GoldbachWork

def mulEmbedding (M : ℕ) (hM : 0 < M) : ℕ ↪ ℕ :=
  ⟨fun k => k * M, fun _ _ h => Nat.eq_of_mul_eq_mul_right hM h⟩

def multipleBlock (K M : ℕ) (hM : 0 < M) : Finset ℕ :=
  (Finset.Ico K (2*K)).map (mulEmbedding M hM)

theorem multipleBlock_card (K M : ℕ) (hM : 0 < M) :
    (multipleBlock K M hM).card = K := by
  simp [multipleBlock]
  omega

theorem multipleBlock_bounds (K M : ℕ) (hM : 0 < M) {n : ℕ}
    (hn : n ∈ multipleBlock K M hM) : K*M ≤ n ∧ n < 2*(K*M) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
  have h := Finset.mem_Ico.mp hk
  change K*M ≤ k*M ∧ k*M < 2*(K*M)
  exact ⟨Nat.mul_le_mul_right _ h.1,
    Nat.mul_assoc 2 K M ▸ Nat.mul_lt_mul_of_pos_right h.2 hM⟩

theorem multipleBlock_even (K M : ℕ) (hM : 0 < M) (hEven : Even M)
    {n : ℕ} (hn : n ∈ multipleBlock K M hM) : Even n := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hn
  rcases hEven with ⟨t, ht⟩
  exact ⟨k*t, by change k*M = k*t + k*t; rw [ht, Nat.mul_add]⟩

theorem multipleBlock_filter_card (K M : ℕ) (hM : 0 < M) (p : ℕ → Prop)
    [DecidablePred p] :
    ((multipleBlock K M hM).filter p).card =
      ((Finset.Ico K (2*K)).filter (fun k => p (k*M))).card := by
  rw [multipleBlock, Finset.filter_map, Finset.card_map]
  rfl

end GoldbachWork

namespace GoldbachWork

def arithmeticProgression (P : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ n : ℕ, n ∈ P ↔ ∃ i : ℕ, i < P.card ∧ n = a + i*d

theorem multipleBlock_isAP (K M : ℕ) (hM : 0 < M) :
    arithmeticProgression (multipleBlock K M hM) := by
  refine ⟨K*M, M, hM, ?_⟩
  intro n
  rw [multipleBlock_card]
  constructor
  · intro hn
    obtain ⟨k, hk, hkn⟩ := Finset.mem_map.mp hn
    have hk' := Finset.mem_Ico.mp hk
    refine ⟨k-K, by omega, ?_⟩
    change k*M = n at hkn
    rw [← hkn, ← Nat.add_mul]
    congr 1
    omega
  · rintro ⟨i, hi, hni⟩
    apply Finset.mem_map.mpr
    refine ⟨K+i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    change (K+i)*M = n
    rw [hni, Nat.add_mul]


end GoldbachWork

namespace GoldbachWork

-- This is the quoted analytic estimate, not an   or a theorem proved here.
def longProgressionEstimate (R S : ℕ → ℝ) (γ δ c lam0 : ℝ) : Prop :=
  by
    classical
    exact ∀ (N : ℕ) (P : Finset ℕ), 3 ≤ N → arithmeticProgression P →
      (∀ n ∈ P, N ≤ n ∧ n ≤ 2*N) →
      Real.log (P.card : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * (N : ℝ)))) ^ (2 + δ)) →
      ∀ θ : ℝ, (1/2 : ℝ) * Real.exp (-(Real.log (P.card : ℝ)) ^ γ) ≤ θ →
      ((P.filter (fun n : ℕ => Even n ∧ |R n - (n : ℝ)*S n| > (n : ℝ)*θ)).card : ℝ)
        < Real.sqrt (P.card : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log (P.card : ℝ) * Real.log (Real.log (P.card : ℝ))))

theorem multiples_from_progression (R S : ℕ → ℝ) (γ δ c lam0 : ℝ)
    (hCore : longProgressionEstimate R S γ δ c lam0) (M K : ℕ)
    (hM : 2 ≤ M) (hEven : Even M) (hK : 2 ≤ K)
    (hSize : Real.log (K : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3*((K*M : ℕ) : ℝ)))) ^ (2+δ))) :
    (by
      classical
      exact ((Finset.Ico K (2*K)).filter (fun k : ℕ =>
        |R (k*M) - ((k*M : ℕ) : ℝ) * S (k*M)| >
          ((k*M : ℕ) : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ))).card <
        Real.sqrt (K : ℝ) * Real.exp (-c * Real.sqrt (Real.log (K : ℝ) * Real.log (Real.log (K : ℝ))))) := by
  classical
  have hMp : 0 < M := by omega
  let P := multipleBlock K M hMp
  let theta : ℝ := Real.exp (-(Real.log (K : ℝ)) ^ γ)
  have hcard : P.card = K := multipleBlock_card K M hMp
  have hN : 3 ≤ K*M := by
    have hprod : 2*2 ≤ K*M := Nat.mul_le_mul hK hM
    omega
  have hP : arithmeticProgression P := multipleBlock_isAP K M hMp
  have hspan : ∀ n ∈ P, K*M ≤ n ∧ n ≤ 2*(K*M) := by
    intro n hn
    obtain ⟨lo, hi⟩ := multipleBlock_bounds K M hMp hn
    exact ⟨lo, hi.le⟩
  have hPT : Real.log (P.card : ℝ) ≥
      max lam0 ((1 + Real.log (Real.log (3*((K*M : ℕ) : ℝ)))) ^ (2+δ)) := by
    rw [hcard]
    exact hSize
  have hThreshold : (1/2 : ℝ) * Real.exp (-(Real.log (P.card : ℝ)) ^ γ) ≤ theta := by
    rw [hcard]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)
  have hBound := hCore (K*M) P hN hP hspan hPT theta hThreshold
  rw [hcard] at hBound
  let p : ℕ → Prop := fun n => |R n - (n : ℝ)*S n| > (n : ℝ)*theta
  have hEq : P.filter (fun n => Even n ∧ p n) = P.filter p := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,multipleBlock_even K M hMp hEven h.1,h.2⟩⟩
  change ((P.filter (fun n => Even n ∧ p n)).card : ℝ) < _ at hBound
  rw [hEq, multipleBlock_filter_card K M hMp p] at hBound
  exact hBound


end GoldbachWork

namespace GoldbachWork

/-- Loss of a factor 2 for the two signs is absorbed by halving the exponent
    once c * s >= log 2. Valid for any real arguments meeting that bound. -/
theorem absorb_two_signs (c s : ℝ) (h : Real.log 2 ≤ c * s) :
    2 * Real.exp (-(2*c)*s) ≤ Real.exp (-c*s) := by
  calc
    2 * Real.exp (-(2*c)*s) = Real.exp (Real.log 2 + (-(2*c)*s)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (-c*s) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- In the stated size range the two signed exceptional-set bounds combine
    with a strict final bound. This lemma introduces no analytic hypotheses
    beyond the two input bounds and the indicated elementary size inequality. -/
theorem combine_signed_bounds (mass Bplus Bminus c s : ℝ) (hmass : 0 ≤ mass)
    (hsize : Real.log 2 ≤ c * s)
    (hp : Bplus < mass * Real.exp (-(2*c)*s))
    (hn : Bminus < mass * Real.exp (-(2*c)*s)) :
    Bplus + Bminus < mass * Real.exp (-c*s) := by
  have h := absorb_two_signs c s hsize
  calc
    Bplus + Bminus < mass * Real.exp (-(2*c)*s) + mass * Real.exp (-(2*c)*s) := by
      exact add_lt_add hp hn
    _ = mass * (2 * Real.exp (-(2*c)*s)) := by ring
    _ ≤ mass * Real.exp (-c*s) := mul_le_mul_of_nonneg_left h hmass


end GoldbachWork

namespace GoldbachWork

/-- Algebraic conversion of a counting-via-energy estimate into a lower
bound on the normalised convolution energy. For convolution powers, put
r = 2j, b = the deviation-set cardinality, E = the unnormalised energy. -/
theorem normalize_moment (b A E r : ℝ) (hb : 0 < b) (hA : 0 < A)
    (hE : 0 ≤ E) (hr : 0 < r) (h : b ≤ A * E^(1/r)) :
    1 / A^r ≤ E / b^r := by
  have raised := Real.rpow_le_rpow hb.le h hr.le
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hE _), ← Real.rpow_mul hE,
    one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one] at raised
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hb _)]
  simpa [mul_comm] using raised


end GoldbachWork

namespace GoldbachWork

private theorem strict_decrease_over_steps (n : ℕ) (hn : 0<n) (f : ℕ → ℝ)
    (B : ℝ) (h : ∀ i < n, B < f i - f (i+1)) :
    (n : ℝ)*B < f 0 - f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := h n (Nat.lt_succ_self n)
    by_cases hz : n = 0
    · subst n
      simpa using hstep
    · have hprev := ih (by omega) (fun i hi => h i (by omega))
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith

/-- If the total log-loss is at most n*B, one consecutive step loses at
most B. Apply to logged convolution powers at the dyadic indices. -/
theorem exists_small_decrease (n : ℕ) (hn : 0<n) (f : ℕ → ℝ)
    (B : ℝ) (h : f 0 - f n ≤ (n : ℝ)*B) :
    ∃ i < n, f i - f (i+1) ≤ B := by
  by_contra! hall
  exact (not_lt_of_ge h) (strict_decrease_over_steps n hn f B hall)

theorem exists_small_log_ratio (n : ℕ) (hn : 0<n) (P : ℕ → ℝ)
    (hpos : ∀ i, 0<P i) (B : ℝ)
    (h : Real.log (P 0) - Real.log (P n) ≤ (n : ℝ)*B) :
    ∃ i < n, Real.log (P i / P (i+1)) ≤ B := by
  obtain ⟨i, hi, hs⟩ := exists_small_decrease n hn (fun i => Real.log (P i)) B h
  refine ⟨i,hi,?_⟩
  rwa [Real.log_div (hpos i).ne' (hpos (i+1)).ne']

end GoldbachWork

namespace GoldbachWork

/-- The exponent and logarithmic powers of Lemma 17 are exactly what follows
from the signed counting-via-energy bound. This isolates the analytic input
as a transparent hypothesis rather than inserting it as an  . -/
theorem normalize_goldbach_moment (b C θ E m L j : ℝ)
    (hb : 0 < b) (hC : 0 < C) (hθ : 0 < θ) (hE : 0 ≤ E)
    (hm : 0 < m) (hL : 0 < L) (hj : 0 < j)
    (h : b ≤ C * (1/θ) * E^(1/(2*j)) * m^(1/(4*j)) * L^(1+1/(2*j))) :
    θ^(2*j) / (C^(2*j) * m^(1/2:ℝ) * L^(2*j+1)) ≤ E/b^(2*j) := by
  let A := C / θ * m^(1/(4*j)) * L^(1+1/(2*j))
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : b ≤ A * E^(1/(2*j)) := by
    calc
      b ≤ C * (1/θ) * E^(1/(2*j)) * m^(1/(4*j)) * L^(1+1/(2*j)) := h
      _ = A * E^(1/(2*j)) := by dsimp [A]; simp only [div_eq_mul_inv, one_mul]; ring
  have hn := normalize_moment b A E (2*j) hb hA hE (by positivity) hc
  have hmj : (1/(4*j))*(2*j) = (1/2 : ℝ) := by field_simp [hj.ne']; norm_num
  have hLj : (1+1/(2*j))*(2*j) = 2*j+1 := by field_simp [hj.ne']
  have hexpand : A^(2*j) = C^(2*j)/θ^(2*j) * m^(1/2:ℝ) * L^(2*j+1) := by
    dsimp [A]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hC.le hθ.le,
      ← Real.rpow_mul hm.le, ← Real.rpow_mul hL.le, hmj, hLj]
  rw [hexpand] at hn
  have ht : θ^(2*j) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  have hc' : C^(2*j) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hm' : m^(1/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hL' : L^(2*j+1) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  convert hn using 1
  field_simp [ht, hc', hm', hL']

end GoldbachWork

namespace GoldbachWork

/-- Upgrade the logarithmic gain once the log-log term and fixed constant
    have been absorbed. This is the quantitative arithmetic in the last
    step of Theorem 3A(ii). -/
theorem progression_log_gain (lam a U p ε : ℝ)
    (hlam : 1 < lam) (ha : 0 < a) (hU : 0 < U)
    (htrade : U ≤ 2 * lam^p)
    (hsize : Real.log 2 - Real.log a + (1/2) * Real.log (Real.log lam) ≤
       (1/2-p-ε) * Real.log lam) :
    ε * Real.log lam ≤ Real.log (a * Real.sqrt (lam / Real.log lam) / U) := by
  have hlam0 : 0 < lam := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hpos : 0 < lam / Real.log lam := div_pos hlam0 hlog
  have hs : 0 < Real.sqrt (lam / Real.log lam) := Real.sqrt_pos.2 hpos
  have hL := Real.log_le_log hU htrade
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos hlam0 _).ne',
    Real.log_rpow hlam0] at hL
  rw [Real.log_div (mul_pos ha hs).ne' hU.ne', Real.log_mul ha.ne' hs.ne',
    Real.sqrt_eq_rpow, Real.log_rpow hpos, Real.log_div hlam0.ne' hlog.ne']
  nlinarith only [hL,hsize]

/-- The square-root factor from Proposition 18 converts the lower log gain
    into the printed square-root-of-product exponent. -/
theorem progression_exponent_gain (lam a U ε η : ℝ)
    (hlam : 1 < lam) (hη : 0 ≤ η)
    (hlog : ε * Real.log lam ≤ Real.log (a * Real.sqrt (lam / Real.log lam) / U)) :
    η * ε * Real.sqrt (lam * Real.log lam) ≤
      η * Real.sqrt (lam / Real.log lam) *
        (1 + Real.log (a * Real.sqrt (lam / Real.log lam) / U)) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hL : 0 < Real.log lam := Real.log_pos hlam
  have hLsqrt : Real.sqrt (Real.log lam) ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  have hprod : Real.sqrt (lam / Real.log lam) * Real.log lam =
      Real.sqrt (lam * Real.log lam) := by
    rw [Real.sqrt_div hlam0, Real.sqrt_mul hlam0]
    calc
      Real.sqrt lam / Real.sqrt (Real.log lam) * Real.log lam =
          Real.sqrt lam / Real.sqrt (Real.log lam) * (Real.sqrt (Real.log lam))^2 :=
        congrArg (fun z => Real.sqrt lam / Real.sqrt (Real.log lam) * z) (Real.sq_sqrt hL.le).symm
      _ = Real.sqrt lam * Real.sqrt (Real.log lam) := by field_simp [hLsqrt]
  have hgt : ε * Real.log lam ≤ 1 + Real.log (a * Real.sqrt (lam / Real.log lam) / U) := by
    linarith
  calc
    η * ε * Real.sqrt (lam * Real.log lam) =
      (η * Real.sqrt (lam / Real.log lam)) * (ε * Real.log lam) := by rw [← hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgt (mul_nonneg hη (Real.sqrt_nonneg _))

end GoldbachWork

namespace GoldbachWork
open Filter Asymptotics

theorem eventual_log_overhead (a t : ℝ) (ht : 0<t) :
    ∀ᶠ lam : ℝ in atTop, Real.log 2 - Real.log a +
      (1/2)*Real.log (Real.log lam) ≤ t*Real.log lam := by
  have hll : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ t * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound ht
  have hbig : ∀ᶠ x : ℝ in atTop, (2*(Real.log 2 - Real.log a))/t ≤ x :=
    eventually_ge_atTop _
  filter_upwards [Real.tendsto_log_atTop.eventually hll,
    Real.tendsto_log_atTop.eventually hbig, eventually_gt_atTop (1:ℝ)] with lam h1 h2 h3
  have hl : 0≤Real.log lam := (Real.log_pos h3).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl] at h1
  have ha := (div_le_iff₀ ht).mp h2
  have hl' := (le_abs_self (Real.log (Real.log lam))).trans h1
  linarith

theorem threshold_power_squeeze (lam H γ δ p : ℝ)
    (hlam : 1≤lam) (hH : 0≤H) (hδ : 0<δ)
    (hbig : H^(2+δ) ≤ lam) (hγp : γ ≤ p) (hδp : 1/(2+δ) ≤ p) :
    H + lam^γ ≤ 2*lam^p := by
  have ht : 0 < 2+δ := by linarith
  have hcast := Real.rpow_le_rpow (Real.rpow_nonneg hH _) hbig
    (by positivity : 0≤(1/(2+δ):ℝ))
  have mul_cancel : (2+δ)*(1/(2+δ)) = 1 := by field_simp [ht.ne']
  rw [← Real.rpow_mul hH, mul_cancel, Real.rpow_one] at hcast
  have hH' := hcast.trans (Real.rpow_le_rpow_of_exponent_le hlam hδp)
  have hγ := Real.rpow_le_rpow_of_exponent_le hlam hγp
  linarith

end GoldbachWork

namespace GoldbachWork
open Filter

/-- Uniform final real-variable absorption for Appendix C: a strict power
below one half controls the log loss, and the sign factor 2 can be absorbed. -/
theorem eventual_appC_gain (a η p : ℝ) (ha : 0<a) (hη : 0<η) (hp : p<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ lam : ℝ in atTop, ∀ U : ℝ, 0<U → U≤2*lam^p →
      U ≤ a * Real.sqrt (lam / Real.log lam) ∧
      (2*c) * Real.sqrt (lam * Real.log lam) ≤
        η * Real.sqrt (lam / Real.log lam) *
          (1+Real.log (a * Real.sqrt (lam / Real.log lam) / U)) ∧
      Real.log 2 ≤ c * Real.sqrt (lam * Real.log lam) := by
  let ε := (1/2-p)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have ht : 0<1/2-p-ε := by dsimp [ε]; linarith
  let c := η*ε/2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  have hbig : ∀ᶠ lam : ℝ in atTop, (Real.log 2/c)^2 ≤ Real.log lam :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventual_log_overhead a _ ht, hbig, eventually_gt_atTop (1:ℝ)]
    with lam hsize hlarge hlam
  intro U hU hUp
  have hlog := progression_log_gain lam a U p ε hlam ha hU hUp hsize
  have hlogpos := Real.log_pos hlam
  have hr : 0<a * Real.sqrt (lam / Real.log lam) / U := by
    exact div_pos (mul_pos ha (Real.sqrt_pos.2 (div_pos (by linarith) hlogpos))) hU
  have hlog0 : 0≤Real.log (a * Real.sqrt (lam / Real.log lam) / U) :=
    (mul_nonneg hε.le hlogpos.le).trans hlog
  have hfeasible : U ≤ a * Real.sqrt (lam / Real.log lam) := by
    have hratio := (Real.log_nonneg_iff hr).mp hlog0
    simpa only [one_mul] using (le_div_iff₀ hU).mp hratio
  have hexp := progression_exponent_gain lam a U ε η hlam hη.le hlog
  have hlog_le : Real.log lam ≤ lam * Real.log lam := by
    simpa using mul_le_mul_of_nonneg_right hlam.le hlogpos.le
  have hsq := Real.sqrt_le_sqrt (hlarge.trans hlog_le)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.sqrt_sq (div_nonneg hlog2 hc.le)] at hsq
  have habsorb : Real.log 2 ≤ c * Real.sqrt (lam * Real.log lam) := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hsq
  refine ⟨hfeasible, ?_, habsorb⟩
  have hcEq : 2*c=η*ε := by dsimp [c]; ring
  rwa [hcEq]

end GoldbachWork

namespace GoldbachWork

noncomputable def deviators (P : Finset ℕ) (D : ℕ → ℝ) (θ : ℝ) : Finset ℕ :=
  by classical exact P.filter (fun n => Even n ∧ (n:ℝ)*θ < |D n|)

noncomputable def signedDeviators
    (P : Finset ℕ) (D : ℕ → ℝ) (θ sign : ℝ) : Finset ℕ :=
  by classical exact P.filter (fun n => Even n ∧ (n:ℝ)*θ < sign * D n)

theorem abs_count_le_sum (P : Finset ℕ) (D : ℕ → ℝ) (θ : ℝ) :
    (deviators P D θ).card ≤
      (signedDeviators P D θ 1).card + (signedDeviators P D θ (-1)).card := by
  classical
  have hsub : deviators P D θ ⊆ signedDeviators P D θ 1 ∪ signedDeviators P D θ (-1) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hP, hE, hD⟩
    apply Finset.mem_union.mpr
    rcases lt_abs.mp hD with hl|hr
    · exact Or.inl (Finset.mem_filter.mpr ⟨hP,hE,by simpa using hl⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hP,hE,by simpa using hr⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

noncomputable def windowH (N : ℕ) : ℝ := 1 + Real.log (Real.log (3 * (N:ℝ)))
noncomputable def baseGain (lam : ℝ) : ℝ := Real.sqrt (lam/Real.log lam)
noncomputable def appCGain (lam a U η : ℝ) : ℝ :=
  η * baseGain lam * (1 + Real.log (a*baseGain lam/U))

/-- Hypothesis corresponding to the SET-SAVING statement of Proposition 18.
This is a named proposition; we have not declared it as an  . -/
def twoSignedAppC (D : ℕ → ℝ) : Prop :=
  ∃ η a base : ℝ, 0<η ∧ 0<a ∧ 2^10≤base ∧
    ∀ (N : ℕ) (P : Finset ℕ) (θ : ℝ), 3≤N → arithmeticProgression P →
      (∀ n∈P, N≤n ∧ n≤2*N) →
      base ≤ Real.log (P.card:ℝ) → 0<θ → θ≤1 →
      let lam := Real.log (P.card:ℝ)
      let U := windowH N + Real.log (1/θ)
      U ≤ a*baseGain lam →
        ((signedDeviators P D θ 1).card : ℝ) < Real.sqrt (P.card:ℝ) * Real.exp (-appCGain lam a U η) ∧
        ((signedDeviators P D θ (-1)).card : ℝ) < Real.sqrt (P.card:ℝ) * Real.exp (-appCGain lam a U η)

theorem windowH_pos (N : ℕ) (hN : 3≤N) : 0 < windowH N := by
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hun : Real.exp 1 < 3 * (N:ℝ) := Real.exp_one_lt_three.trans (by linarith)
  have hlog : 1 < Real.log (3 * (N:ℝ)) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hun
  exact add_pos (by norm_num) (Real.log_pos hlog)

theorem twoSigned_implies_exact (D : ℕ → ℝ) (hyp : twoSignedAppC D)
    (γ δ : ℝ) (hγ : 0<γ) (hγ₂ : γ<1/2) (hδ : 0<δ) :
    ∃ c L0 : ℝ, 0<c ∧ 2^10≤L0 ∧
      ∀ (N : ℕ) (P : Finset ℕ), 3≤N → arithmeticProgression P →
      (∀ n∈P, N≤n ∧ n≤2*N) →
      Real.log (P.card:ℝ) ≥ max L0 ((windowH N)^(2+δ)) →
      let l := Real.log (P.card:ℝ)
      ((deviators P D (Real.exp (-l^γ))).card : ℝ) <
        Real.sqrt (P.card:ℝ) * Real.exp (-c * Real.sqrt (l*Real.log l)) := by
  obtain ⟨η,a,base,hη,ha,hbase,hProp⟩ := hyp
  let p := max γ (1/(2+δ))
  have hs : (1/(2+δ):ℝ)<1/2 := by
    apply (div_lt_iff₀ (by linarith : 0<2+δ)).mpr
    linarith
  have hp : p<1/2 := max_lt hγ₂ hs
  obtain ⟨c,hc,hgain⟩ := eventual_appC_gain a η p ha hη hp
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hgain
  refine ⟨c,max base T,hc,hbase.trans (le_max_left _ _),?_⟩
  intro N P hN hAP hSpan hSz
  let l := Real.log (P.card:ℝ)
  have hL0 : max base T ≤ l := (le_max_left _ _).trans hSz
  have hbase' : base ≤ l := (le_max_left _ _).trans hL0
  have hT' : T ≤ l := (le_max_right _ _).trans hL0
  have hl : 1≤l := by
    have hh : (2:ℝ)^10≤l := hbase.trans hbase'
    norm_num at hh
    linarith
  have hlp : 0<l := by linarith
  let θ := Real.exp (-l^γ)
  have hθ : 0<θ := Real.exp_pos _
  have hθ₁ : θ≤1 := by
    change Real.exp (-l^γ) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.rpow_nonneg hlp.le _))
  let U := windowH N + l^γ
  have hU : 0<U := add_pos (windowH_pos N hN) (Real.rpow_pos_of_pos hlp _)
  have hSz' : (windowH N)^(2+δ)≤l := (le_max_right _ _).trans hSz
  have hUp : U≤2*l^p :=
    threshold_power_squeeze l (windowH N) γ δ p hl (windowH_pos N hN).le hδ hSz'
      (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hFeas,hExp,hTwo⟩ := hT l hT' U hU hUp
  have hθLog : Real.log (1/θ) = l^γ := by
    dsimp [θ]
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hF : windowH N + Real.log (1/θ) ≤ a*baseGain l := by rwa [hθLog]
  obtain ⟨hPlus,hMinus⟩ := hProp N P θ hN hAP hSpan hbase' hθ hθ₁ hF
  rw [hθLog] at hPlus hMinus
  have hmon : Real.exp (-appCGain l a U η) ≤ Real.exp (-(2*c)*Real.sqrt (l*Real.log l)) := by
    apply Real.exp_le_exp.mpr
    simpa [appCGain, baseGain, neg_mul] using neg_le_neg hExp
  have hscale := mul_le_mul_of_nonneg_left hmon (Real.sqrt_nonneg (P.card:ℝ))
  have hSum := combine_signed_bounds (Real.sqrt (P.card:ℝ))
    ((signedDeviators P D θ 1).card:ℝ) ((signedDeviators P D θ (-1)).card:ℝ)
    c (Real.sqrt (l*Real.log l)) (Real.sqrt_nonneg _) hTwo (hPlus.trans_le hscale) (hMinus.trans_le hscale)
  have hCount : ((deviators P D θ).card:ℝ) ≤
      ((signedDeviators P D θ 1).card:ℝ)+((signedDeviators P D θ (-1)).card:ℝ) := by
    exact_mod_cast abs_count_le_sum P D θ
  exact hCount.trans_lt hSum

end GoldbachWork

namespace GoldbachWork

noncomputable def referenceR (n : ℕ) : ℝ := by
  classical
  exact let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
        ∑ p ∈ Finset.range (n+1), w p * w (n-p)

noncomputable def referenceS (n : ℕ) : ℝ := by
  classical
  exact let twin := fun p : ℕ =>
          if Nat.Prime p ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1
        let C2 := ∏' p : ℕ, twin p
        2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2)

noncomputable def referenceD (n : ℕ) : ℝ := referenceR n - (n:ℝ)*referenceS n

/-- Exact frozen statement, reduced to the Proposition 18 signed estimate.
The explicit hypothesis is the remaining proof obligation, not an  . -/
theorem frozen_target_from_appC (hAppC : twoSignedAppC referenceD) : (
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (γ δ : ℝ), 0 < γ → γ < 1/2 → 0 < δ → ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧ ∀ (M K : ℕ), 2 ≤ M → Even M → 2 ≤ K → Real.log (K : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * ((K * M : ℕ) : ℝ)))) ^ (2 + δ)) → ((Finset.Ico K (2 * K)).filter (fun k : ℕ => |R (k * M) - ((k * M : ℕ) : ℝ) * S (k * M)| > ((k * M : ℕ) : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ))).card < Real.sqrt (K : ℝ) * Real.exp (-c * Real.sqrt (Real.log (K : ℝ) * Real.log (Real.log (K : ℝ))))
) := by
  classical
  dsimp only
  intro γ δ hγ hγ₂ hδ
  obtain ⟨c,L0,hc,hL0,hExact⟩ := twoSigned_implies_exact referenceD hAppC γ δ hγ hγ₂ hδ
  refine ⟨c,L0,hc,hL0,?_⟩
  intro M K hM hEven hK hSize
  have hMp : 0<M := by omega
  let P := multipleBlock K M hMp
  have hcard : P.card = K := multipleBlock_card K M hMp
  have hN : 3≤K*M := by
    have hp : 2*2≤K*M := Nat.mul_le_mul hK hM
    omega
  have hspan : ∀ n∈P, K*M≤n ∧ n≤2*(K*M) := by
    intro n hn
    obtain ⟨lo,hi⟩ := multipleBlock_bounds K M hMp hn
    exact ⟨lo,hi.le⟩
  have hcond : Real.log (P.card:ℝ) ≥ max L0 ((windowH (K*M))^(2+δ)) := by
    rw [hcard]
    exact hSize
  have hBound := hExact (K*M) P hN (multipleBlock_isAP K M hMp) hspan hcond
  dsimp only at hBound
  rw [hcard] at hBound
  let θ := Real.exp (-(Real.log (K:ℝ))^γ)
  let p : ℕ → Prop := fun n => (n:ℝ)*θ < |referenceD n|
  have hFilter : deviators P referenceD θ = P.filter p := by
    ext n
    simp only [deviators, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,multipleBlock_even K M hMp hEven h.1,h.2⟩⟩
  change ((deviators P referenceD θ).card:ℝ) < _ at hBound
  rw [hFilter, multipleBlock_filter_card K M hMp p] at hBound
  exact hBound

end GoldbachWork

namespace GoldbachWork

/-- Logarithmic incidence inequality in the last two steps of Proposition 18.
Here t is the length of the progression found by the covering argument. -/
theorem incidence_progression_log_bound (t C θ L A d : ℝ)
    (ht : 0<t) (hC : 0<C) (hθ : 0<θ) (hL : 0<L)
    (h : t * Real.exp (-(2*A)-d) ≤ C * (1/θ)^2 * Real.sqrt t * L^3) :
    Real.log t ≤ 2*Real.log C + 4*Real.log (1/θ) +
      6*Real.log L + 4*A + 2*d := by
  have hpos : 0 < t * Real.exp (-(2*A)-d) := mul_pos ht (Real.exp_pos _)
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.sqrt_pos.2 ht).ne',
    Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow ht, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Pure arithmetic contradiction after the entropy and covering witnesses
have supplied the incidence bound. This is the numeric content of (94) and
the final step of Proposition 18. -/
theorem appC_final_contradiction (lam ell S η z U A y c6 c7 c10 : ℝ)
    (hlam : 0<lam) (hS : 0≤S) (hell : 0≤ell) (hη : 0≤η)
    (hc6 : 0≤c6) (hc7 : 0≤c7) (hc10 : 0≤c10)
    (hz0 : 0≤z) (hz : z≤3*η*S)
    (hU : U≤η*S*ell) (hA : A≤η*S*ell) (hy : y≤3*η*S*ell)
    (hSquare : S^2*ell = lam)
    (hConst : 15*c6*c10*η^2≤1/12) (hlarge : 3*c7*η*S*ell≤lam/12)
    (hind : lam/3 ≤ c7*y+c6*c10*z*(U+A+y)) : False := by
  have hsum : U+A+y ≤ 5*η*S*ell := by linarith only [hU,hA,hy]
  have hzprod : z*(U+A+y) ≤ 15*η^2*lam := by
    calc
      z*(U+A+y) ≤ z*(5*η*S*ell) := mul_le_mul_of_nonneg_left hsum hz0
      _ ≤ (3*η*S)*(5*η*S*ell) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 15*η^2*(S^2*ell) := by ring
      _ = _ := by rw [hSquare]
  have hyterm : c7*y ≤ lam/12 := by
    calc
      c7*y ≤ c7*(3*η*S*ell) := mul_le_mul_of_nonneg_left hy hc7
      _ = 3*c7*η*S*ell := by ring
      _ ≤ _ := hlarge
  have hprod : c6*c10*z*(U+A+y) ≤ lam/12 := by
    calc
      c6*c10*z*(U+A+y) = (c6*c10)*(z*(U+A+y)) := by ring
      _ ≤ (c6*c10)*(15*η^2*lam) := mul_le_mul_of_nonneg_left hzprod (mul_nonneg hc6 hc10)
      _ = (15*c6*c10*η^2)*lam := by ring
      _ ≤ (1/12)*lam := mul_le_mul_of_nonneg_right hConst hlam.le
      _ = _ := by ring
  linarith only [hind,hyterm,hprod,hlam]

end GoldbachWork

namespace GoldbachWork
open scoped BigOperators

/-- Density truncation, low atoms: the squared mass of weights ≤ a is
at most a times their remaining mass. -/
theorem low_weight_sq_bound {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (hf : ∀ i∈s, 0≤f i) (hsmall : ∀ i∈s, f i≤a) :
    ∑ i∈s, (f i)^2 ≤ a * ∑ i∈s, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_right (hsmall i hi) (hf i hi)
  simpa [pow_two] using h

/-- Density truncation, high atoms: their mass is at most the squared
mass divided by their common weight threshold. -/
theorem high_weight_mass_bound {α : Type} (s : Finset α) (f : α → ℝ) (a sqMass : ℝ)
    (ha : 0<a) (hlarge : ∀ i∈s, a≤f i) (hPi : (∑ i∈s, (f i)^2)≤sqMass) :
    (∑ i∈s, f i) ≤ sqMass/a := by
  apply (le_div_iff₀ ha).mpr
  calc
    (∑ i∈s, f i)*a = ∑ i∈s, f i*a := by rw [Finset.sum_mul]
    _ ≤ ∑ i∈s, (f i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [pow_two] using mul_le_mul_of_nonneg_left (hlarge i hi) (ha.le.trans (hlarge i hi))
    _ ≤ sqMass := hPi

/-- A level set above a positive weight is small if the total mass is ≤1. -/
theorem heavy_support_card_bound {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (ha : 0<a) (hlarge : ∀ i∈s, a≤f i) (hMass : (∑ i∈s, f i)≤1) :
    (s.card:ℝ) ≤ 1/a := by
  apply (le_div_iff₀ ha).mpr
  calc
    (s.card:ℝ)*a = ∑ _i∈s, a := by simp [nsmul_eq_mul]
    _ ≤ ∑ i∈s, f i := Finset.sum_le_sum hlarge
    _ ≤ 1 := hMass

end GoldbachWork

namespace GoldbachWork

/-- Numeric heart of the weighted inverse step: after truncation, use its
smaller convolution norm bound and its support cap to obtain the exact
energy hypothesis for the subsequent Balog–Szemerédi–Gowers step. -/
theorem bsg_energy_from_truncation (n K sqMass E convNorm : ℝ)
    (hn : 0≤n) (hK : 0<K) (hP : 0<sqMass)
    (hnCap : n≤64*K/sqMass)
    (hConv : (23/32:ℝ)*Real.sqrt (sqMass/K) ≤ convNorm)
    (hMajorant : convNorm^2 ≤ (64*K*sqMass)^4*E) :
    n^3 / ((2:ℝ)^43*K^8) ≤ E := by
  have hConv0 : 0≤convNorm :=
    (mul_nonneg (by norm_num : (0:ℝ)≤23/32) (Real.sqrt_nonneg _)).trans hConv
  have hLower : (23/32:ℝ)^2*(sqMass/K) ≤ convNorm^2 := by
    have hq := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0:ℝ)≤23/32) (Real.sqrt_nonneg _)) hConv 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hP.le hK.le)] at hq
    exact hq
  have hq : (23/32:ℝ)^2 ≤ (64:ℝ)^4*K^5*sqMass^3*E := by
    have hmul := mul_le_mul_of_nonneg_right (hLower.trans hMajorant)
      (div_nonneg hK.le hP.le)
    calc
      (23/32:ℝ)^2 = ((23/32:ℝ)^2*(sqMass/K))*(K/sqMass) := by
        field_simp [hK.ne',hP.ne']
      _ ≤ ((64*K*sqMass)^4*E)*(K/sqMass) := hmul
      _ = _ := by field_simp [hP.ne']
  have hB : n*sqMass ≤ 64*K := (le_div_iff₀ hP).mp hnCap
  have hCube := pow_le_pow_left₀ (mul_nonneg hn hP.le) hB 3
  have hE : 0≤E := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg convNorm).trans hMajorant) (by positivity)
  have hF : n^3*sqMass^3 ≤ 64^3*K^3 := by
    simpa only [mul_pow] using hCube
  have hF' : ((n^3)*sqMass^3)*((64:ℝ)^4*K^5*sqMass^3*E) ≤
      (64^3*K^3)*((64:ℝ)^4*K^5*sqMass^3*E) :=
    mul_le_mul_of_nonneg_right hF (by positivity)
  have hLeft : (n^3*sqMass^3)*(23/32:ℝ)^2 ≤ (64:ℝ)^7*K^8*sqMass^3*E := by
    calc
      (n^3*sqMass^3)*(23/32:ℝ)^2 ≤
        (n^3*sqMass^3)*((64:ℝ)^4*K^5*sqMass^3*E) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ _ := hF'
      _ = _ := by ring
  have hP3 : 0<sqMass^3 := by positivity
  have hscaled : n^3*(23/32:ℝ)^2 ≤ (64:ℝ)^7*K^8*E := by
    apply (mul_le_mul_iff_of_pos_right hP3).mp
    convert hLeft using 1 <;> ring
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^43*K^8)).mpr
  have hConst : (64:ℝ)^7 ≤ (23/32:ℝ)^2*2^43 := by norm_num
  have hcomp := mul_le_mul_of_nonneg_right hConst (by positivity : 0≤K^8*E)
  have hh : n^3*(23/32:ℝ)^2 ≤ ((2:ℝ)^43*K^8*E)*(23/32:ℝ)^2 := by
    exact hscaled.trans (by convert hcomp using 1 <;> ring)
  have hh' := (mul_le_mul_iff_of_pos_right (by norm_num : (0:ℝ)<(23/32)^2)).mp hh
  simpa only [mul_comm E] using hh'

end GoldbachWork

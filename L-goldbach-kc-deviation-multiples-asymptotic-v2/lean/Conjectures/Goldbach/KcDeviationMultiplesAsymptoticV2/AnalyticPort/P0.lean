import Mathlib
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.AnalyticPort.Hypotheses
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge

/- Local research port from Goldbach-Proofs/goldbach-proofs commit 66883d24,
KcDeviationAdditiveStructure/P0 through B7. The only analytic assumptions
introduced here are explicit theorem parameters with precisely the types
of the two named theorems supplied by the official Main baseline. -/


/- Original public source: KcDeviationAdditiveStructure/P0.lean. -/

namespace KCDevAddPort

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction DirichletCharacter
open scoped BigOperators Topology Interval Classical

noncomputable section

set_option maxHeartbeats 4000000 in
instance unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4000000 in
def wPrime (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

set_option maxHeartbeats 4000000 in
def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

set_option maxHeartbeats 4000000 in
def C2Const : ℝ :=
  ∏' p : ℕ, twinFactor p

set_option maxHeartbeats 4000000 in
def RPrime (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), wPrime p * wPrime (n - p)

set_option maxHeartbeats 4000000 in
def SSing (n : ℕ) : ℝ :=
  2 * C2Const * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

set_option maxHeartbeats 4000000 in
def wLap (N u : ℝ) : ℂ :=
  ((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * I

set_option maxHeartbeats 4000000 in
def LVal (N : ℝ) : ℝ := Real.log (3 * N)

set_option maxHeartbeats 4000000 in
def HVal (N : ℝ) : ℝ := 1 + Real.log (LVal N)

set_option maxHeartbeats 4000000 in
def PArc (N : ℝ) : ℝ := Real.sqrt N

set_option maxHeartbeats 4000000 in
def QArc (N : ℝ) : ℕ := Nat.floor (Real.sqrt N / 3)

set_option maxHeartbeats 4000000 in
def FSum (N : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight N)

set_option maxHeartbeats 4000000 in
def JModel (N : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  GoldbachDensityCircle.arcModel N (PArc N) (QArc N) (GoldbachDensity.majorProfile N)

set_option maxHeartbeats 4000000 in
def DDiff (N : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  FSum N x - JModel N x

set_option maxHeartbeats 4000000 in
def ramanujanSum (q b : ℕ) : ℂ :=
  ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q),
    Complex.exp (2 * (Real.pi : ℂ) * I * (b : ℂ) * (c : ℂ) / (q : ℂ))

set_option maxHeartbeats 4000000 in
def sApprox (N : ℝ) (q b : ℕ) (u : ℝ) : ℂ :=
  ramanujanSum q b / ((q.totient : ℂ) * wLap N u)

set_option maxHeartbeats 4000000 in
def zeroSlice {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℤ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ (k : ℝ) ≤ z.im ∧ z.im < (k : ℝ) + 1 ∧ Goldbach.regularizedL χ z = 0}

set_option maxHeartbeats 4000000 in
def zeroSliceSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) (k : ℤ) : ℂ :=
  ∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator
    (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
      GoldbachDensity.gammaKernel z ρ) ρ

set_option maxHeartbeats 4000000 in
def ZChar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑' k : ℤ, zeroSliceSum χ z k

set_option maxHeartbeats 4000000 in
def LChar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) •
    ∫ t : ℝ, Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
      GoldbachDensity.gammaKernel z (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)

set_option maxHeartbeats 4000000 in
/-- Smooth C2 step function on the unit interval: 0 for s <= 0, 1 for s >= 1,
quintic Hermite polynomial 10 s^3 - 15 s^4 + 6 s^5 on [0, 1]. -/
def quinticStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if 1 ≤ s then 1
  else 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

set_option maxHeartbeats 4000000 in
/-- Explicit C2 bump equal to 1 on [0, log(201/100)], supported in [log(53/100), log 3]. -/
def kappaBump (t : ℝ) : ℝ :=
  let a := Real.log (53 / 100 : ℝ)
  let b := Real.log (201 / 100 : ℝ)
  let c := Real.log (3 : ℝ)
  if t ≤ 0 then quinticStep ((t - a) / (0 - a))
  else if t ≤ b then 1
  else quinticStep ((c - t) / (c - b))

set_option maxHeartbeats 4000000 in
def kappaTilt (α t : ℝ) : ℝ :=
  kappaBump t * Real.exp (α * t)

set_option maxHeartbeats 4000000 in
def xVar (T t : ℝ) : ℝ :=
  (2 * Real.pi * T * Real.exp t)⁻¹

set_option maxHeartbeats 4000000 in
def hJac (T t : ℝ) : ℝ :=
  (2 * Real.pi * Real.sqrt (1 - (xVar T t) ^ 2))⁻¹

set_option maxHeartbeats 4000000 in
def yAng (T t : ℝ) : ℝ :=
  Real.arcsin (xVar T t)

set_option maxHeartbeats 4000000 in
def uOf (U T t : ℝ) : ℝ :=
  U * Real.sqrt (Real.exp (2 * t) - (2 * Real.pi * T) ^ (-2 : ℤ))

set_option maxHeartbeats 4000000 in
def crossKernel (α T a b : ℝ) : ℂ :=
  ∫ t : ℝ in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
    ((kappaTilt α t * hJac T t * Real.exp (-(a + b) * yAng T t) : ℝ) : ℂ) *
      Complex.exp (((a - b) * t : ℝ) * I)

set_option maxHeartbeats 4000000 in
def negDevSet (N : ℝ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun n => N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    RPrime n - (n : ℝ) * SSing n < -(1 / 2 : ℝ) * (n : ℝ))


set_option maxHeartbeats 4000000 in
def signedDevSet (N ϑ sgn : ℝ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun n => N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
    sgn * (RPrime n - (n : ℝ) * SSing n) < -ϑ * (n : ℝ))

set_option maxHeartbeats 4000000 in
lemma PArc_pos {N : ℝ} (hN : 9 ≤ N) : 0 < PArc N :=
  Real.sqrt_pos.mpr (by linarith)

set_option maxHeartbeats 4000000 in
lemma QArc_pos {N : ℝ} (hN : 9 ≤ N) : 1 ≤ QArc N := by
  unfold QArc
  have hsq : (3 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact Nat.le_floor (by linarith)

set_option maxHeartbeats 4000000 in
lemma two_PArc_QArc_lt {N : ℝ} (hN : 9 ≤ N) : 2 * PArc N * (QArc N : ℝ) < N := by
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hfl : (QArc N : ℝ) ≤ Real.sqrt N / 3 := Nat.floor_le (by positivity)
  have hsq2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  unfold PArc
  nlinarith

end

end KCDevAddPort


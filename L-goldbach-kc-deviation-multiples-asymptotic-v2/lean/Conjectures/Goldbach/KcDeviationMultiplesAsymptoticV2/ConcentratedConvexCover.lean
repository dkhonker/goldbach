import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.WeightedInverse
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.WeightedCoverScale
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TupleMassTranslate
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.HeavyCoverMass
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.LinearRankCovering
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.ConvexProgressionLines

namespace GoldbachWork
open scoped BigOperators Pointwise
open KcFifthLog

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Weighted inversion, convex covering, and translation into one cover cell. -/
theorem concentrated_convex_cover (C : ℝ) (hC : 1≤C)
    (hcover : linearRankCoveringInput C)
    (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ) (hj : 1≤j)
    (K A : ℝ) (hK : 1≤K)
    (henergy : tupleMoment B j / K ≤ tupleMoment B (2*j))
    (hprod : Real.exp (-2*A) ≤ (B.card:ℝ)*tupleMoment B j) :
    let z := Real.log (2*K)
    let y := z*Real.log (2+z)
    let M := 10000000*C
    ∃ (Q B' : Finset ℤ) (x : ℤ) (r : ℕ) (T : Set (Fin r→ℝ))
      (φ : IntLattice r →+ ℤ), Q.Nonempty ∧ B'.Nonempty ∧ B'⊆B ∧
      (∀ b∈B', b-x∈Q) ∧
      (B.card:ℝ)*Real.exp (-(M*y))≤(Q.card:ℝ) ∧
      Real.exp (-(2*A+M*y)) ≤ (B'.card:ℝ)/(Q.card:ℝ) ∧ (r:ℝ)≤M*z ∧
      Convex ℝ T ∧ (∀ v∈T, -v∈T) ∧
      (∀ q∈Q, ∃ v : IntLattice r, latticeReal v∈T ∧ φ v=q) ∧
      (∀ v : IntLattice r, latticeReal v∈T → φ v∈Q) := by
  classical
  intro z y M
  let P := tupleMoment B j
  let U := tupleSupport B j
  let f := tupleWeight B j
  let G : ℝ := (2*K)^1320
  let w := Real.log (2*G)
  let cs := 1320*z
  let cq := 4000000*C*y
  have hP : 0<P := tupleMoment_pos hB j
  have hC0 : 0≤C := zero_le_one.trans hC
  have hB0 : (0:ℝ)<B.card := Nat.cast_pos.mpr hB.card_pos
  obtain ⟨hz,hzy,hG,hGexp,h64,hw,hwz,hwlog⟩ := weighted_cover_scale K hK
  have hGexp' : G=Real.exp cs := hGexp
  have hG0 : 0<G := by rw [hGexp']; exact Real.exp_pos _
  have hy : 0≤y := by
    change z≤2*y at hzy
    linarith only [hz,hzy]
  have henergy' : P / K ≤ convolutionEnergy U f := by
    rw [← tupleMoment_double]
    exact henergy
  obtain ⟨S,hSU,hS,hslo,hshi,hSS,hsf⟩ :=
    weighted_inverse_sumset (f := f) (P := P) (K := K)
      (fun a _ => tupleWeight_nonneg B j a) (tupleWeight_sum hB j) rfl hP hK henergy'
  change 1/(G*P)≤(S.card:ℝ) at hslo
  change (S.card:ℝ)≤G/P at hshi
  change ((S+S).card:ℝ)≤G*S.card at hSS
  obtain ⟨Q,F,hQ,hSF,hF,r,hr,T,φ,hT,hcompact,hconv,hsymm,hfrom,hto⟩ :=
    hcover S G hS hG hSS
  have hcq : C*(w*Real.log (2+w))≤cq := by
    exact (mul_le_mul_of_nonneg_left hwlog hC0).trans_eq (by dsimp [cq]; ring)
  have hQ' : (Q.card:ℝ)≤Real.exp cq*(S.card:ℝ) :=
    hQ.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcq) (Nat.cast_nonneg _))
  have hF' : (F.card:ℝ)≤Real.exp cq := hF.trans (Real.exp_le_exp.mpr hcq)
  have hFQ : F.Nonempty ∧ Q.Nonempty := by
    obtain ⟨s,hs⟩ := hS
    obtain ⟨a,ha,q,hq,_⟩ := Finset.mem_add.mp (hSF hs)
    exact ⟨⟨a,ha⟩,⟨q,hq⟩⟩
  let W (a : ℤ) := Q.image (fun q => a+q)
  let f0 (u : ℤ) := if u∈U then f u else 0
  have hf0 (u : ℤ) : 0≤f0 u := by dsimp [f0]; split_ifs; exacts [tupleWeight_nonneg B j u, le_rfl]
  have hcov (s : ℤ) (hs : s∈S) : ∃ a∈F, s∈W a := by
    obtain ⟨a,ha,q,hq,rfl⟩ := Finset.mem_add.mp (hSF hs)
    exact ⟨a,ha,Finset.mem_image.mpr ⟨q,hq,rfl⟩⟩
  obtain ⟨a,ha,hma⟩ := cover_mass_witness F hFQ.1 S W f0 _ hF' hf0 hcov
  have hmlo : (S.card:ℝ)*(P*Real.exp (-cs))≤∑ s∈S, f0 s := by
    have hscale : P*Real.exp (-cs)≤P/(64*K) := by
      rw [Real.exp_neg, ← hGexp', ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hP.le (by positivity) h64
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun s hs => by
      have hmem : s∈U := hSU hs
      rw [show f0 s = f s from if_pos hmem]
      exact hscale.trans (hsf s hs))
  have hWa : (W a).Nonempty := hFQ.2.image _
  obtain ⟨u,hu⟩ := tuple_mass_forces_translate B (W a) hB hWa j hj
  let B' := B.filter (fun b => b-u∈W a)
  have hmass_eq : (∑ s∈W a, f0 s) = ∑ s∈U.filter (fun s => s∈W a), f s := by
    simp only [f0,← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter,and_comm]
  have hmass : (B.card:ℝ)*((S.card:ℝ)*(P*Real.exp (-cs)))/Real.exp cq≤(B'.card:ℝ) := by
    have hm : (S.card:ℝ)*(P*Real.exp (-cs))/Real.exp cq ≤ (∑ s∈W a, f0 s) :=
      (div_le_iff₀ (Real.exp_pos cq)).2 (by
        rw [mul_comm (∑ s∈W a, f0 s)]
        exact hmlo.trans hma)
    rw [hmass_eq] at hm
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hm hB0.le).trans hu
  have hslo' : Real.exp (-cs) / P≤(S.card:ℝ) := by
    rw [Real.exp_neg,← hGexp', ←one_div,div_div]
    exact hslo
  have hshi' : (S.card:ℝ)≤Real.exp cs / P :=
    hGexp' ▸ hshi
  have hsub : B'⊆B := Finset.filter_subset _ _
  have hbq (b : ℤ) (hb : b∈B') : b-(u+a)∈Q := by
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
    rwa [show b-(u+a)=q by omega]
  have hcard : (B'.card:ℝ)≤Q.card := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun b : ℤ => b-(u+a)) hbq
      (fun s _ t _ hst => by change s-(u+a)=t-(u+a) at hst; omega)
  have hQ0 : (0:ℝ)<Q.card := Nat.cast_pos.mpr hFQ.2.card_pos
  obtain ⟨hqs,hBs⟩ := concentration_density_bookkeeping _ _ _ _ _ _ cs cq cs
    hB0 hQ0 hP hslo' hshi' hQ' hmass hcard hprod
  have hB'0 : 0<(B'.card:ℝ) := by
    have hh := (Real.exp_pos _).trans_le hBs
    exact (div_pos_iff.mp hh).elim And.left (fun h => (not_lt_of_ge hQ0.le h.2).elim)
  have hB' : B'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB'0)
  have hcs : cs≤2640*y := by
    change z≤2*y at hzy
    dsimp only [cs]
    linarith only [hzy]
  have hM : 3*cs+2*cq≤M*y := by
    have hCy := mul_le_mul_of_nonneg_right hC hy
    dsimp only [M,cq]
    nlinarith only [hcs,hCy,mul_nonneg hC0 hy]
  have hcs0 : 0≤cs := by dsimp only [cs]; positivity
  have hcq0 : 0≤cq := by dsimp only [cq]; positivity
  have hqM : cs+cs+cq≤M*y := by linarith only [hM,hcs0,hcq0]
  have hrM : (r:ℝ)≤M*z := by
    have hh := mul_le_mul_of_nonneg_left hwz hC0
    change (r:ℝ)≤C*w at hr
    dsimp only [M]
    nlinarith only [hr,hh,mul_nonneg hC0 hz.le]
  refine ⟨Q,B',u+a,r,T,φ,hFQ.2,hB',hsub,hbq,?_,?_,hrM,hconv,hsymm,hfrom,hto⟩
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hqM])) hB0.le).trans hqs
  · exact (Real.exp_le_exp.mpr (by linarith only [hM])).trans hBs

end GoldbachWork

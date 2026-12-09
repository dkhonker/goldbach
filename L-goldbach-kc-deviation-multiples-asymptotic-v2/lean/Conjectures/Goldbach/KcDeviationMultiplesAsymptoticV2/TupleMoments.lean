import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.WeightedInverse
/- Source-derived finite tuple identities from the pinned public
KcDeviationExceptionFifthLog/Combinatorics.lean, isolated from unverified
imports. -/
namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i, f i) = (∑ i, g i) then 1 else 0

end KcFifthLog
namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable section

private def tupleSum (B : Finset ℤ) (j : ℕ) (f : Fin j → B) : ℤ :=
  ∑ i, (f i : ℤ)

/-- The finite set of possible values of the sum of an ordered tuple. -/
def tupleSupport (B : Finset ℤ) (j : ℕ) : Finset ℤ :=
  univ.image (tupleSum B j)

private def tupleCount (B : Finset ℤ) (j : ℕ) (z : ℤ) : ℝ :=
  ((univ.filter (fun f => tupleSum B j f = z)).card : ℕ)

/-- The sum distribution of an ordered tuple drawn uniformly from the given set. -/
def tupleWeight (B : Finset ℤ) (j : ℕ) (z : ℤ) : ℝ :=
  tupleCount B j z / (B.card : ℝ) ^ j

def tupleMoment (B : Finset ℤ) (j : ℕ) : ℝ :=
  ∑ z ∈ tupleSupport B j, tupleWeight B j z ^ 2

theorem tupleWeight_nonneg (B : Finset ℤ) (j : ℕ) (z : ℤ) : 0 ≤ tupleWeight B j z := by
  unfold tupleWeight tupleCount
  positivity

private theorem tupleWeight_of_not_mem {B : Finset ℤ} {j : ℕ} {z : ℤ}
    (hz : z ∉ tupleSupport B j) : tupleWeight B j z = 0 := by
  have he : univ.filter (fun f => tupleSum B j f = z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hz (mem_image.mpr ⟨f, mem_univ _, (mem_filter.mp hf).2⟩)
  simp [tupleWeight, tupleCount, he]

private theorem sum_tupleCount (B : Finset ℤ) (j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B j, tupleCount B j z * φ z) =
      ∑ f : Fin j → B, φ (tupleSum B j f) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleSum B j)
    (s := (univ : Finset (Fin j → B))) (t := tupleSupport B j)
    (fun f hf => Finset.mem_image_of_mem _ hf) (fun f => φ (tupleSum B j f))]
  apply Finset.sum_congr rfl
  intro z hz
  rw [tupleCount, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  rw [(mem_filter.mp hf).2]

private theorem sum_tupleWeight (B : Finset ℤ) (j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B j, tupleWeight B j z * φ z) =
      (∑ f : Fin j → B, φ (tupleSum B j f)) / (B.card : ℝ) ^ j := by
  simp only [tupleWeight, div_mul_eq_mul_div, ← Finset.sum_div, sum_tupleCount]

theorem tupleWeight_sum {B : Finset ℤ} (hB : B.Nonempty) (j : ℕ) :
    (∑ z ∈ tupleSupport B j, tupleWeight B j z) = 1 := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  simpa [Fintype.card_fun, Fintype.card_coe, hcard] using sum_tupleWeight B j (fun _ => 1)

theorem tupleMoment_pos {B : Finset ℤ} (hB : B.Nonempty) (j : ℕ) : 0 < tupleMoment B j := by
  unfold tupleMoment
  have h : ∃ z ∈ tupleSupport B j, 0 < tupleWeight B j z := by
    by_contra! hn
    have hh := Finset.sum_nonpos hn
    rw [tupleWeight_sum hB j] at hh
    norm_num at hh
  obtain ⟨z, hz, hp⟩ := h
  exact Finset.sum_pos' (fun x hx => sq_nonneg _) ⟨z, hz, sq_pos_of_pos hp⟩

private theorem sum_tuple_subtype (B : Finset ℤ) (j : ℕ) (F : (Fin j → ℤ) → ℝ) :
    (∑ f : Fin j → B, F (fun i => ↑(f i))) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), F f := by
  refine Finset.sum_bij (fun f _ i => (f i : ℤ)) ?_ ?_ ?_ ?_
  · intro f hf
    exact Fintype.mem_piFinset.mpr (fun i => (f i).property)
  · intro a ha b hb hab
    exact funext (fun i => Subtype.ext (congrFun hab i))
  · intro g hg
    exact ⟨fun i => ⟨g i, Fintype.mem_piFinset.mp hg i⟩, mem_univ _, rfl⟩
  · intro f hf
    rfl

private theorem sum_tupleCount_square (B : Finset ℤ) (j : ℕ) :
    (∑ z ∈ tupleSupport B j, tupleCount B j z ^ 2) = energy j B := by
  simp only [pow_two, sum_tupleCount]
  unfold energy
  rw [← sum_tuple_subtype]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← sum_tuple_subtype]
  unfold tupleCount tupleSum
  simp only [eq_comm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem tupleMoment_eq_energy (B : Finset ℤ) (j : ℕ) :
    tupleMoment B j = energy j B / (B.card : ℝ) ^ (2 * j) := by
  simp only [tupleMoment, tupleWeight, div_pow, ← Finset.sum_div, sum_tupleCount_square]
  rw [← pow_mul, mul_comm]

private theorem sum_tuple_add (B : Finset ℤ) (i j : ℕ) (φ : ℤ → ℝ) :
    (∑ f : Fin (i + j) → B, φ (tupleSum B (i + j) f)) =
      ∑ (a : Fin i → B), ∑ b : Fin j → B, φ (tupleSum B i a + tupleSum B j b) := by
  rw [← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  simp [tupleSum, Fin.appendEquiv, Fin.sum_univ_add]

private theorem sum_tupleWeight_add (B : Finset ℤ) (i j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B (i + j), tupleWeight B (i + j) z * φ z) =
      ∑ a ∈ tupleSupport B i,
        ∑ b ∈ tupleSupport B j, tupleWeight B i a * (tupleWeight B j b * φ (a + b)) := by
  simp_rw [← Finset.mul_sum, sum_tupleWeight]
  rw [sum_tuple_add]
  simp only [pow_add, ← Finset.sum_div, div_div, mul_comm ((B.card : ℝ) ^ j)]

private theorem sum_tupleWeight_delta (B : Finset ℤ) (j : ℕ) (z : ℤ) :
    (∑ a ∈ tupleSupport B j, tupleWeight B j a * (if a = z then 1 else 0)) = tupleWeight B j z := by
  classical
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  split
  · rfl
  · exact (tupleWeight_of_not_mem (by assumption)).symm

private theorem tupleWeight_add (B : Finset ℤ) (i j : ℕ) (z : ℤ) :
    tupleWeight B (i + j) z = ∑ a ∈ tupleSupport B i, tupleWeight B i a * tupleWeight B j (z - a) := by
  rw [← sum_tupleWeight_delta B (i + j) z, sum_tupleWeight_add]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum, ← sum_tupleWeight_delta B j (z - a)]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  simp only [show a + b = z ↔ b = z - a by omega]

private theorem tupleSupport_add (B : Finset ℤ) (i j : ℕ) :
    tupleSupport B (i + j) = tupleSupport B i + tupleSupport B j := by
  ext z
  simp only [tupleSupport, mem_image, mem_univ, true_and, mem_add]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨_, ⟨fun k => f (Fin.castAdd j k), rfl⟩, _, ⟨fun k => f (Fin.natAdd i k), rfl⟩, ?_⟩
    exact (Fin.sum_univ_add (fun k : Fin (i+j) => (f k : ℤ))).symm
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨Fin.append a b, ?_⟩
    simp [tupleSum, Fin.sum_univ_add]

theorem tupleMoment_double {B : Finset ℤ} (j : ℕ) :
    tupleMoment B (2*j) = convolutionEnergy (tupleSupport B j) (tupleWeight B j) := by
  rw [two_mul, tupleMoment, tupleSupport_add, convolutionEnergy]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  rw [tupleWeight_add, convolve]
  apply Finset.sum_congr rfl
  intro a ha
  split
  · rfl
  · rename_i h
    rw [tupleWeight_of_not_mem h, mul_zero]

private theorem sum_tupleWeight_one (B : Finset ℤ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B 1, tupleWeight B 1 z * φ z) =
      (∑ b ∈ B, φ b) / (B.card : ℝ) := by
  rw [sum_tupleWeight, pow_one, ← (Equiv.funUnique (Fin 1) B).symm.sum_comp]
  simp only [tupleSum, Fin.sum_univ_one, Equiv.funUnique_symm_apply, uniqueElim_const]
  rw [Finset.sum_coe_sort]

theorem tupleMoment_one {B : Finset ℤ} (hB : B.Nonempty) : tupleMoment B 1 = 1 / (B.card : ℝ) := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hs : tupleSupport B 1 = B := by
    ext z
    simp only [tupleSupport, mem_image, mem_univ, true_and, tupleSum, Fin.sum_univ_one]
    constructor
    · rintro ⟨f, rfl⟩
      exact (f 0).property
    · intro hz
      exact ⟨fun _ => ⟨z, hz⟩, rfl⟩
  have hw (z : ℤ) (hz : z ∈ B) : tupleWeight B 1 z = 1 / (B.card : ℝ) := by
    rw [← sum_tupleWeight_delta B 1 z, sum_tupleWeight_one, Finset.sum_ite_eq']
    simp only [hz, ite_true]
  unfold tupleMoment
  rw [hs, Finset.sum_congr rfl (fun z hz => congrArg (fun r : ℝ => r ^ 2) (hw z hz))]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem tupleWeight_succ (B : Finset ℤ) (j : ℕ) (z : ℤ) :
    tupleWeight B (j + 1) z = (∑ b ∈ B, tupleWeight B j (z - b)) / B.card := by
  rw [Nat.add_comm j 1, tupleWeight_add, sum_tupleWeight_one]

private theorem sum_shift_square_le (B : Finset ℤ) (j : ℕ) (Q : Finset ℤ) (c : ℤ) :
    (∑ z ∈ Q, tupleWeight B j (z - c) ^ 2) ≤ tupleMoment B j := by
  let R := Q.image (fun z => z - c)
  calc
    _ = ∑ z ∈ R, tupleWeight B j z ^ 2 := by
      rw [Finset.sum_image]
      intro x hx y hy h
      change x - c = y - c at h
      omega
    _ = ∑ z ∈ R ∩ tupleSupport B j, tupleWeight B j z ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.inter_subset_left) ?_
      intro z hz h
      have hnot : z ∉ tupleSupport B j := fun hpos => h (mem_inter.mpr ⟨hz, hpos⟩)
      simp [tupleWeight_of_not_mem hnot]
    _ ≤ tupleMoment B j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun z _ _ => sq_nonneg _)

theorem tupleMoment_antitone {B : Finset ℤ} (hB : B.Nonempty) : Antitone (tupleMoment B) := by
  apply antitone_nat_of_succ_le
  intro j
  have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hbound (z : ℤ) : tupleWeight B (j + 1) z ^ 2 ≤
      (∑ b ∈ B, tupleWeight B j (z - b) ^ 2) / B.card := by
    have hcs : (∑ b ∈ B, tupleWeight B j (z - b)) ^ 2 ≤
        B.card * ∑ b ∈ B, tupleWeight B j (z - b) ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq B
        (fun _ => (1 : ℝ)) (fun b => tupleWeight B j (z - b))
    rw [tupleWeight_succ, div_pow]
    apply (div_le_div_of_nonneg_right hcs (sq_nonneg (B.card : ℝ))).trans_eq
    field_simp
  calc
    tupleMoment B (j+1) ≤
        ∑ z ∈ tupleSupport B (j+1), (∑ b ∈ B, tupleWeight B j (z - b) ^ 2) / B.card :=
      Finset.sum_le_sum (fun z _ => hbound z)
    _ = (∑ b ∈ B, ∑ z ∈ tupleSupport B (j+1), tupleWeight B j (z - b) ^ 2) / B.card := by
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ tupleMoment B j := by
      apply (div_le_iff₀ hcard).mpr
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun b _ => sum_shift_square_le B j _ b)

/-- The normalized mass in translates of a set is bounded by the maximum one-step mass. -/
theorem tupleWeight_local_bound {B P : Finset ℤ} (hB : B.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    {H : ℝ} (h : ∀ y : ℤ, ((B.filter (fun x => x - y ∈ P)).card : ℝ) ≤ H) (y : ℤ) :
    (∑ x ∈ (tupleSupport B j).filter (fun x => x - y ∈ P), tupleWeight B j x) ≤ H / B.card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 k]
  have hfilter :
      (∑ x ∈ (tupleSupport B (k + 1)).filter (fun x => x - y ∈ P), tupleWeight B (k + 1) x) =
        ∑ x ∈ tupleSupport B (k + 1), tupleWeight B (k + 1) x * (if x - y ∈ P then 1 else 0) := by
    rw [Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  rw [hfilter, sum_tupleWeight_add]
  have hone (a : ℤ) : (∑ b ∈ tupleSupport B 1,
      tupleWeight B 1 b * (if a + b - y ∈ P then (1 : ℝ) else 0)) ≤ H / B.card := by
    rw [sum_tupleWeight_one]
    simp only [show ∀ b : ℤ, a + b - y = b - (y - a) by intro b; omega]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right (h (y - a)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ a ∈ tupleSupport B k, tupleWeight B k a * (H / B.card) := by
      refine Finset.sum_le_sum (fun a ha => ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hone a) (tupleWeight_nonneg B k a)
    _ = _ := by rw [← Finset.sum_mul, tupleWeight_sum hB, one_mul]

end

end KcFifthLog

namespace GoldbachWork
open scoped BigOperators

/-- Cauchy–Schwarz on the actual finite support of the j-fold law. -/
theorem tuple_moment_support_bound (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ) :
    1 ≤ ((KcFifthLog.tupleSupport B j).card:ℝ)*KcFifthLog.tupleMoment B j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (KcFifthLog.tupleSupport B j)
    (fun _ => (1:ℝ)) (KcFifthLog.tupleWeight B j)
  simpa only [one_mul, mul_one, one_pow, KcFifthLog.tupleWeight_sum hB j,
    Finset.sum_const, nsmul_eq_mul, KcFifthLog.tupleMoment] using h

/-- An ordered sum of j points on a progression of length m has at most jm
possible integer values, even when the increment is zero or negative. -/
theorem tuple_progression_support_le (B : Finset ℤ) (a d : ℤ) (m j : ℕ)
    (hm : 0<m) (hj : 0<j)
    (hsub : B ⊆ (Finset.range m).image (fun i : ℕ => a+d*(i:ℤ))) :
    (KcFifthLog.tupleSupport B j).card ≤ j*m := by
  classical
  let L := (Finset.range (j*(m-1)+1)).image (fun i : ℕ => (j:ℤ)*a+d*(i:ℤ))
  calc
    _ ≤ L.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have hchoices (u : Fin j) : ∃ i : ℕ, i<m ∧ (t u : ℤ)=a+d*(i:ℤ) := by
        obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp (hsub (t u).property)
        exact ⟨i, Finset.mem_range.mp hi, hit.symm⟩
      choose i hi hie using hchoices
      refine Finset.mem_image.mpr ⟨∑ u, i u, Finset.mem_range.mpr ?_, ?_⟩
      · have hs : (∑ u, i u) ≤ ∑ _u : Fin j, (m-1) :=
          Finset.sum_le_sum (fun u _ => by have := hi u; omega)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
          Nat.lt_succ_iff] using hs
      · change (j:ℤ)*a+d*((∑ u, i u:ℕ):ℤ)=∑ u, (t u:ℤ)
        simp_rw [hie, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    _ ≤ j*(m-1)+1 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    _ ≤ j*m := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp only [Nat.succ_sub_one, Nat.mul_succ]
      omega

/-- The analytic-free moment fallback used in Lemma 17. -/
theorem tuple_moment_progression_bound (B : Finset ℤ) (hB : B.Nonempty) (a d : ℤ)
    (m j : ℕ) (hm : 0<m) (hj : 0<j)
    (hsub : B ⊆ (Finset.range m).image (fun i : ℕ => a+d*(i:ℤ))) :
    1/((j:ℝ)*(m:ℝ)) ≤ KcFifthLog.tupleMoment B j := by
  apply (div_le_iff₀ (by positivity : 0<(j:ℝ)*(m:ℝ))).mpr
  have hsize : ((KcFifthLog.tupleSupport B j).card:ℝ) ≤ (j:ℝ)*(m:ℝ) := by
    exact_mod_cast tuple_progression_support_le B a d m j hm hj hsub
  calc
    1 ≤ ((KcFifthLog.tupleSupport B j).card:ℝ)*KcFifthLog.tupleMoment B j :=
      tuple_moment_support_bound B hB j
    _ ≤ ((j:ℝ)*(m:ℝ))*KcFifthLog.tupleMoment B j :=
      mul_le_mul_of_nonneg_right hsize (KcFifthLog.tupleMoment_pos hB j).le
    _ = _ := mul_comm _ _


/-- If θ²√m ≤ 1, the elementary support lower bound already implies the
target signed-moment estimate, without using any prime asymptotic. -/
theorem moment_fallback_small_threshold (B : Finset ℤ) (hB : B.Nonempty) (a d : ℤ)
    (m j : ℕ) (hm : 0<m) (hj : 0<j)
    (hsub : B ⊆ (Finset.range m).image (fun i : ℕ => a+d*(i:ℤ)))
    (θ L C : ℝ) (hθ0 : 0≤θ) (hθ1 : θ≤1) (hL : 2≤L) (hC : 1≤C)
    (hcut : θ^2*Real.sqrt (m:ℝ)≤1) :
    θ^(2*j)/(Real.sqrt (m:ℝ)*L*(C*L^2)^j) ≤ KcFifthLog.tupleMoment B j := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hjR : (0:ℝ)<j := by exact_mod_cast hj
  have hL0 : 0<L := by linarith
  have hC0 : 0<C := by linarith
  have hR : 0<Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hmR
  have hden : 2≤C*L^2 := by
    have hsq : (4:ℝ)≤L^2 := by nlinarith only [hL, sq_nonneg (L-2)]
    have hh := mul_le_mul_of_nonneg_right hC (sq_nonneg L)
    linarith only [hsq,hh]
  have h1 : θ^(2*j)*Real.sqrt (m:ℝ)≤1 := by
    apply le_trans _ hcut
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ0 hθ1 (by omega)) hR.le
  have hj_le : (j:ℝ) ≤ L*(C*L^2)^j := by
    have hp : (j:ℝ)≤(2:ℝ)^j := by exact_mod_cast j.lt_two_pow_self.le
    have hbase : 0≤(C*L^2)^j := by positivity
    calc
      _ ≤ (2:ℝ)^j := hp
      _ ≤ (C*L^2)^j := pow_le_pow_left₀ (by norm_num) hden _
      _ ≤ L*(C*L^2)^j := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤L by linarith) hbase
  apply le_trans _ (tuple_moment_progression_bound B hB a d m j hm hj hsub)
  apply (div_le_div_iff₀ (by positivity : 0<Real.sqrt (m:ℝ)*L*(C*L^2)^j)
    (by positivity : 0<(j:ℝ)*(m:ℝ))).mpr
  calc
    _ = θ^(2*j)*(j:ℝ)*(Real.sqrt (m:ℝ))^2 := by
      rw [Real.sq_sqrt hmR.le]
      ring
    _ = (θ^(2*j)*Real.sqrt (m:ℝ))*(j:ℝ)*Real.sqrt (m:ℝ) := by ring
    _ ≤ 1*(j:ℝ)*Real.sqrt (m:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hjR.le) hR.le
    _ ≤ (L*(C*L^2)^j)*Real.sqrt (m:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hj_le hR.le
    _ = _ := by ring


/-- The manuscript's threshold (N+1)^(-1/4) implies the cut used above. -/
theorem small_threshold_cut (N θ m : ℝ) (hN : 0<N+1) (hm : 0≤m)
    (hmN : m≤N+1) (hθ : 0≤θ) (hθN : θ≤(N+1)^(-1/4:ℝ)) :
    θ^2*Real.sqrt m ≤ 1 := by
  have h4 : θ^4≤(N+1)⁻¹ := by
    calc
      _ ≤ ((N+1)^(-1/4:ℝ))^4 := pow_le_pow_left₀ hθ hθN _
      _ = (N+1)⁻¹ := by
        have hcopy := Real.rpow_mul hN.le (-1/4:ℝ) (4:ℝ)
        rw [show (-1/4:ℝ)*4 = -1 by norm_num, Real.rpow_neg_one] at hcopy
        rw [← Real.rpow_natCast]
        exact hcopy.symm
  have hprod : θ^4*m≤1 := by
    calc
      _ ≤ (N+1)⁻¹ * m := mul_le_mul_of_nonneg_right h4 hm
      _ ≤ (N+1)⁻¹ * (N+1) := mul_le_mul_of_nonneg_left hmN (inv_nonneg.mpr hN.le)
      _ = 1 := inv_mul_cancel₀ hN.ne'
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤1)
  rw [mul_pow, ← pow_mul, Real.sq_sqrt hm, one_pow]
  exact hprod

end GoldbachWork

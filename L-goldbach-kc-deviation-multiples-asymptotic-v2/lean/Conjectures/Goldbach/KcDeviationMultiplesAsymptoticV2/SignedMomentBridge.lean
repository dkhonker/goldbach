import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.AnalyticPort.B7
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.NaturalEnergy
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.MultiplesBridge
namespace GoldbachWork
open scoped BigOperators

def signedMomentInput (D : ℕ→ℝ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (P B : Finset ℕ) (sign theta : ℝ) (j : ℕ),
    9≤N → arithmeticProgression P → 2≤P.card →
    (∀ n∈P, N≤n ∧ n≤2*N) →
    (sign=1 ∨ sign=-1) → 0<theta → theta≤1 → 2≤j →
    B.Nonempty → B ⊆ signedDeviators P D theta sign →
      let L := Real.log (3*(N:ℝ))
      theta^(2*(j:ℝ))/(C^(2*(j:ℝ))*Real.sqrt (P.card:ℝ)*L^(2*(j:ℝ)+1)) ≤
        KcFifthLog.tupleMoment (B.map natToIntEmbedding) j

/-- Checked bridge from the signed analytic bound to the normalized
integer convolution moments for each subset of a signed deviation set.
The two GRH statements remain explicit in the theorem context. -/
theorem signed_normalized_moment_of_analytic [GoldbachWork.AnalyticInput] :
    ∃ C : ℝ, 1≤C ∧ signedMomentInput referenceD C := by
  classical
  obtain ⟨C,hC,hB7⟩ := KCDevAddPort.lemma17_signed_additive_bound
  refine ⟨C,hC,?_⟩
  intro N P B sign theta j hN hAP hm hSpan hsign ht0 ht1 hj hB hsub
  obtain ⟨a,d,hd,hP⟩ := hAP
  let F := fun i : ℕ => a+i*d
  let m := P.card
  have hPm : P=(Finset.range m).image F := by
    ext n
    rw [hP n,Finset.mem_image]
    simp only [Finset.mem_range,m,F,eq_comm]
  have hCard : P.card=m := rfl
  have hBsub : B⊆P := fun n hn => (Finset.mem_filter.mp (hsub hn)).1
  have hm' : 2 ≤ m := hCard ▸ hm
  have hSig : -sign=1 ∨ -sign=-1 := by rcases hsign with rfl|rfl <;> norm_num
  have hN' : (9:ℝ)≤N := by exact_mod_cast hN
  have hPspan : ∀ n∈(Finset.range m).image F, (N:ℝ)≤n ∧ (n:ℝ)≤2*(N:ℝ) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := hSpan n (hPm.symm ▸ hn)
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hS : B⊆(Finset.range m).image F := hPm ▸ hBsub
  have hB_eq : KCDevAddPort.signedDevSet (N:ℝ) theta (-sign) B=B := by
    ext n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).1
    · intro hn
      obtain ⟨hPN,hEven,hdev⟩ := Finset.mem_filter.mp (hsub hn)
      obtain ⟨hlo,hhi⟩ := hSpan n hPN
      refine Finset.mem_filter.mpr ⟨hn,by exact_mod_cast hlo,by exact_mod_cast hhi,hEven,?_⟩
      change (-sign) * referenceD n < -theta * (n:ℝ)
      nlinarith only [hdev]
  have hCount := hB7 (N:ℝ) theta (-sign) a d m j B hN' ht0 ht1 hSig hd hm' hj hPspan hS
  rw [hB_eq] at hCount
  dsimp only at hCount
  let E := KcFifthLog.energy j (B.map natToIntEmbedding)
  rw [← natural_integer_tuple_energy B j] at hCount
  let L := Real.log (3*(N:ℝ))
  have hL : 0<L := by
    exact Real.log_pos (by linarith only [hN'])
  have hE : 0≤E := by
    unfold E KcFifthLog.energy
    apply Finset.sum_nonneg
    intro f _
    apply Finset.sum_nonneg
    intro g _
    split_ifs <;> norm_num
  have hb : (0:ℝ)<B.card := Nat.cast_pos.mpr hB.card_pos
  have hj0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have hm0 : (0:ℝ)<P.card := by exact_mod_cast (show 0<P.card by omega)
  have hc0 : 0<C := zero_lt_one.trans_le hC
  have hn := normalize_goldbach_moment (B.card:ℝ) C theta E (P.card:ℝ) L (j:ℝ)
    hb hc0 ht0 hE hm0 hL hj0 hCount
  rw [KcFifthLog.tupleMoment_eq_energy,Finset.card_map]
  rw [Real.sqrt_eq_rpow]
  change _ ≤ E/(B.card:ℝ)^(2*j)
  rw [← Real.rpow_natCast]
  push_cast
  exact hn

end GoldbachWork

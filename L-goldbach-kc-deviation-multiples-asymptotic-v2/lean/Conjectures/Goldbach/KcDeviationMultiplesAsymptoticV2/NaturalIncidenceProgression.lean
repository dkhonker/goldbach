import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.TrimProgression
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.SignedMomentBridge
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.MomentTwoIncidence
namespace GoldbachWork

noncomputable section

def integerLine (t : ℕ) (a d : ℤ) : Finset ℤ :=
  (Finset.range t).image (fun i : ℕ => a+(i:ℤ)*d)

theorem integerLine_pos_orientation (t : ℕ) (a d : ℤ) (hd : d≠0) :
    ∃ a' d' : ℤ, 0<d' ∧ integerLine t a d=integerLine t a' d' := by
  classical
  by_cases hn : 0<d
  · exact ⟨a,d,hn,rfl⟩
  refine ⟨a+((t-1:ℕ):ℤ)*d,-d,by omega,?_⟩
  unfold integerLine
  ext n
  simp only [Finset.mem_image,Finset.mem_range]
  constructor <;> rintro ⟨i,hi,rfl⟩
  · refine ⟨t-1-i,by omega,?_⟩
    have hrev : ((t-1-i:ℕ):ℤ)=((t-1:ℕ):ℤ)-(i:ℤ) :=
      Int.ofNat_sub (by omega)
    rw [hrev]
    ring
  · refine ⟨t-1-i,by omega,?_⟩
    have hrev : ((t-1-i:ℕ):ℤ)=((t-1:ℕ):ℤ)-(i:ℤ) :=
      Int.ofNat_sub (by omega)
    rw [hrev]
    ring

theorem trim_integer_line_to_natural_window (N t : ℕ) (a d : ℤ) (hd : d≠0)
    (B : Finset ℕ) (hB : B.Nonempty)
    (hwindow : ∀ b∈B, N≤b ∧ b≤2*N)
    (hline : B.map natToIntEmbedding ⊆ integerLine t a d) :
    ∃ P : Finset ℕ, arithmeticProgression P ∧ P.card≤t ∧ B⊆P ∧
      ∀ p∈P, N≤p ∧ p≤2*N := by
  classical
  obtain ⟨a',d',hd',heq⟩ := integerLine_pos_orientation t a d hd
  rw [heq] at hline
  let s : Finset ℕ := (Finset.range t).filter (fun (i : ℕ) => a'+(i:ℤ)*d' ∈ B.map natToIntEmbedding)
  have hs (b : ℕ) (hb : b∈B) : ∃ i∈s, (b:ℤ)=a'+(i:ℤ)*d' := by
    have hh : (b:ℤ) ∈ B.map natToIntEmbedding :=
      Finset.mem_map.mpr ⟨b,hb,rfl⟩
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (hline hh)
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm ▸ hh⟩,he.symm⟩
  have hs0 : s.Nonempty := by
    obtain ⟨b,hb⟩ := hB
    obtain ⟨i,hi,_⟩ := hs b hb
    exact ⟨i,hi⟩
  have hsW (i : ℕ) (hi : i∈s) : (N:ℤ)≤a'+(i:ℤ)*d' ∧ a'+(i:ℤ)*d'≤(2:ℤ)*N := by
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).2
    change (b:ℤ)=a'+(i:ℤ)*d' at he
    rw [←he]
    exact ⟨by exact_mod_cast (hwindow b hb).1,by exact_mod_cast (hwindow b hb).2⟩
  obtain ⟨k,m,hm,hmt,hsK,hKm⟩ := trim_progression_to_window s hs0 t
    (Finset.filter_subset _ _) a' d' N (2*(N:ℤ)) hd'.le hsW
  let A := (a'+(k:ℤ)*d').toNat
  let D := d'.toNat
  have hA : (A:ℤ)=a'+(k:ℤ)*d' := by
    apply Int.toNat_of_nonneg
    simpa using (Int.natCast_nonneg N).trans (hKm 0 (by omega)).1
  have hD : (D:ℤ)=d' := Int.toNat_of_nonneg hd'.le
  have hD0 : 0<D := by exact_mod_cast (show (0:ℤ)<(D:ℤ) by rw [hD]; exact hd')
  let emb : ℕ ↪ ℕ := ⟨fun i => A+i*D,fun i j hij => by
    change A+i*D=A+j*D at hij
    exact Nat.eq_of_mul_eq_mul_right hD0 (Nat.add_left_cancel hij)⟩
  let P := (Finset.range m).map emb
  have hP : P.card=m := by simp [P]
  have hPf (i : ℕ) : (emb i:ℤ)=a'+((k+i:ℕ):ℤ)*d' := by
    change ((A+i*D:ℕ):ℤ)=_
    push_cast
    rw [hA,hD]
    ring
  refine ⟨P,⟨A,D,hD0,?_⟩,hP ▸ hmt,?_,?_⟩
  · intro n
    rw [hP]
    change (n∈(Finset.range m).map emb) ↔ _
    simp only [Finset.mem_map,Finset.mem_range]
    exact ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩,fun ⟨i,hi,he⟩ => ⟨i,hi,he.symm⟩⟩
  · intro b hb
    obtain ⟨i,hi,hbi⟩ := hs b hb
    obtain ⟨hki,him⟩ := hsK i hi
    apply Finset.mem_map.mpr
    refine ⟨i-k,Finset.mem_range.mpr him,?_⟩
    have he := hPf (i-k)
    rw [show k+(i-k)=i by omega,←hbi] at he
    exact_mod_cast he
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    have he := hKm i (Finset.mem_range.mp hi)
    rw [← hPf] at he
    exact ⟨by exact_mod_cast he.1,by exact_mod_cast he.2⟩

/-- Incidence of a signed deviation subset with any integer line.  The line
need not start in the analytic range and may have negative common step. -/
theorem signed_integer_line_incidence {D : ℕ→ℝ} {C : ℝ} (hC : 1≤C)
    (hMoment : signedMomentInput D C)
    (N t : ℕ) (hN : 9≤N) (ht : 2≤t) (a d : ℤ) (hd : d≠0)
    (B : Finset ℕ) (hsB : B.map natToIntEmbedding ⊆ integerLine t a d)
    (sign θ : ℝ) (hs : sign=1 ∨ sign=-1) (hθ0 : 0<θ) (hθ1 : θ≤1)
    (hwindow : ∀ b∈B, N≤b ∧ b≤2*N)
    (hdev : ∀ b∈B, Even b ∧ θ*(b:ℝ)< sign*D b) :
    let L := Real.log (3*(N:ℝ))
    (B.card:ℝ) ≤ C^4*(1/θ)^4*Real.sqrt (t:ℝ)*L^5 := by
  intro L
  have hN' : (9:ℝ)≤N := by exact_mod_cast hN
  have hL : 1≤L := by
    change 1≤Real.log (3*(N:ℝ))
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith only [hN']))
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hC0 : 0<C := lt_of_lt_of_le zero_lt_one hC
  have h4 : (1:ℝ)≤C^4 := one_le_pow₀ hC
  have hθ4 : (1:ℝ)≤(1/θ)^4 := one_le_pow₀ ((le_div_iff₀ hθ0).2 (by simpa using hθ1))
  have hLt : (1:ℝ)≤L^5 := one_le_pow₀ hL
  have ht' : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have htL : 1≤Real.sqrt (t:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht'
  by_cases hb : B.card≤1
  · exact (by exact_mod_cast hb : (B.card:ℝ)≤1).trans
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hθ4) htL) hLt)
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P,hAP,hPt,hBP,hWP⟩ := trim_integer_line_to_natural_window N t a d hd B hB hwindow hsB
  have hP : 2≤P.card := by
    have hle := Finset.card_le_card hBP
    omega
  have hBS : B⊆signedDeviators P D θ sign := fun b h => Finset.mem_filter.mpr
    ⟨hBP h,(hdev b h).1,by rw [mul_comm]; exact (hdev b h).2⟩
  have hm := hMoment N P B sign θ 2 hN hAP hP hWP hs hθ0 hθ1 (by decide) hB hBS
  change θ^(2*(2:ℝ))/(C^(2*(2:ℝ))*Real.sqrt (P.card:ℝ)*L^(2*(2:ℝ)+1))≤_ at hm
  rw [show (2:ℝ)*2=(4:ℕ) by norm_num,
    show ((4:ℕ):ℝ)+1=(5:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast] at hm
  have hB' : (B.map natToIntEmbedding).Nonempty := hB.map
  have hpR : (0:ℝ)<P.card := by exact_mod_cast (show 0<P.card by omega)
  have hm' : θ^4/(Real.sqrt (P.card:ℝ)*L*((C^2)*L^2)^2)≤KcFifthLog.tupleMoment (B.map natToIntEmbedding) 2 := by
    convert hm using 1 <;> ring
  have hi := incidence_from_second_convolution_moment (B.map natToIntEmbedding)
    hB' θ (P.card:ℝ) L (C^2) hθ0 hpR hL0 (by positivity) hm'
  rw [Finset.card_map,←one_div] at hi
  calc
    _ ≤ C^4*(1/θ)^4*Real.sqrt (P.card:ℝ)*L^5 := by
      convert hi using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hPt)) (by positivity))
      (by positivity)
end

end GoldbachWork

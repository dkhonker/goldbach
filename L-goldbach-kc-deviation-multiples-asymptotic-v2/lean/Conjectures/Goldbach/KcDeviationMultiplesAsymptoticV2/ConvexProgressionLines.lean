import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace GoldbachWork

abbrev IntLattice (r : ℕ) := Fin r → ℤ

def latticeReal {r : ℕ} (x : IntLattice r) : Fin r → ℝ := fun i => (x i : ℝ)

def integerResidue (ℓ : ℕ) (hℓ : 0 < ℓ) (z : ℤ) : Fin ℓ := by
  have hℓ' : (0:ℤ)<ℓ := by exact_mod_cast hℓ
  have h0 : 0≤z % (ℓ:ℤ) := Int.emod_nonneg _ hℓ'.ne'
  have hlt : z % (ℓ:ℤ)<(ℓ:ℤ) := Int.emod_lt_of_pos _ hℓ'
  exact ⟨(z % (ℓ:ℤ)).toNat, by omega⟩

theorem int_sub_divmod (ℓ : ℕ) (hℓ : 0 < ℓ) (z w : ℤ)
    (h : integerResidue ℓ hℓ z = integerResidue ℓ hℓ w) :
    ∃ b : ℤ, w-z = (ℓ:ℤ)*b := by
  have hp : (0:ℤ)<ℓ := by exact_mod_cast hℓ
  have h0z := Int.emod_nonneg z hp.ne'
  have h0w := Int.emod_nonneg w hp.ne'
  have hh := congrArg Fin.val h
  change (z % (ℓ:ℤ)).toNat = (w % (ℓ:ℤ)).toNat at hh
  have hrem : z % (ℓ:ℤ) = w % (ℓ:ℤ) := by omega
  refine ⟨w/(ℓ:ℤ)-z/(ℓ:ℤ), ?_⟩
  rw [mul_sub]
  have hz := Int.emod_add_mul_ediv z (ℓ:ℤ)
  have hw := Int.emod_add_mul_ediv w (ℓ:ℤ)
  linarith only [hrem,hz,hw]

theorem lattice_congruent_representatives {r ℓ : ℕ} (hℓ : 0<ℓ)
    (Q : Finset ℤ) (rep : Q → IntLattice r) (hsize : ℓ^r<Q.card) :
    ∃ q q' : Q, q≠q' ∧ ∃ v : IntLattice r, rep q' - rep q = (ℓ:ℤ) • v := by
  classical
  let residues (q : Q) (i : Fin r) := integerResidue ℓ hℓ (rep q i)
  have hcard : Fintype.card (Fin r → Fin ℓ) < Fintype.card Q := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hsize
  obtain ⟨q,q',hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt residues hcard
  have hx (i : Fin r) := int_sub_divmod ℓ hℓ (rep q i) (rep q' i) (congrFun heq i)
  choose v hv using hx
  refine ⟨q,q',hne,v,?_⟩
  funext i
  exact hv i

/-- A finite image of the lattice points of a convex body contains a long
one-dimensional progression once there are more images than residues.
Injectivity of the lattice homomorphism on the body is not required. -/
theorem long_line_of_lattice_image {r ℓ : ℕ} (hℓ : 0<ℓ)
    (Q : Finset ℤ) (C : Set (Fin r → ℝ)) (hc : Convex ℝ C)
    (φ : IntLattice r →+ ℤ)
    (horigin : ∀ q ∈ Q, ∃ x : IntLattice r, latticeReal x ∈ C ∧ φ x = q)
    (honto : ∀ x : IntLattice r, latticeReal x ∈ C → φ x ∈ Q)
    (hsize : ℓ^r<Q.card) :
    ∃ a d : ℤ, d≠0 ∧
      (Finset.range (ℓ+1)).image (fun i : ℕ => a+(i:ℤ)*d) ⊆ Q := by
  classical
  have H (q : Q) := horigin q.val q.property
  choose rep hC hrep using H
  obtain ⟨q,q',hne,v,hv⟩ := lattice_congruent_representatives hℓ Q rep hsize
  have hφ := congrArg φ hv
  rw [map_sub, map_zsmul, hrep q', hrep q] at hφ
  have hd : φ v≠0 := by
    intro hzero
    rw [hzero, smul_zero] at hφ
    exact hne (Subtype.ext (sub_eq_zero.mp hφ).symm)
  refine ⟨φ (rep q),φ v,hd,?_⟩
  intro y hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have hk' : k≤ℓ := by
    have := Finset.mem_range.mp hk
    omega
  have hℓR : (0:ℝ)<ℓ := by exact_mod_cast hℓ
  have hkR : (k:ℝ)≤ℓ := by exact_mod_cast hk'
  let t : ℝ := (k:ℝ)/(ℓ:ℝ)
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := (div_le_one hℓR).2 hkR
  have hsegment : (1-t) • latticeReal (rep q) + t • latticeReal (rep q') ∈ C :=
    hc (hC q) (hC q') (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hw : latticeReal (rep q + (k:ℤ) • v) =
      (1-t) • latticeReal (rep q) + t • latticeReal (rep q') := by
    funext i
    have h := congrFun hv i
    change rep q' i - rep q i = (ℓ:ℤ)*v i at h
    have hrel : (rep q' i:ℝ) - (rep q i:ℝ) = (ℓ:ℝ)*(v i:ℝ) := by exact_mod_cast h
    change ((rep q i + (k:ℤ)*v i : ℤ):ℝ) =
      (1-t)*(rep q i:ℝ)+t*(rep q' i:ℝ)
    push_cast
    have hrel' : (rep q' i:ℝ) = (rep q i:ℝ)+(ℓ:ℝ)*(v i:ℝ) := by linarith only [hrel]
    rw [hrel']
    dsimp [t]
    field_simp [hℓR.ne']; ring
  have hy' := honto _ (hw ▸ hsegment)
  rw [map_add,map_zsmul] at hy'
  simpa only [zsmul_eq_mul,Int.cast_ofNat,Int.cast_id] using hy'


open scoped Pointwise BigOperators

/-- Difference sets of symmetric convex lattice images have cardinality at
most 4^r times that of the original image. A distinct representative for
each image is enough; no properness hypothesis is used. -/
theorem difference_card_of_convex_lattice_image {r : ℕ}
    (Q : Finset ℤ) (C : Set (Fin r → ℝ)) (hc : Convex ℝ C)
    (hsym : ∀ x ∈ C, -x ∈ C)
    (φ : IntLattice r →+ ℤ)
    (horigin : ∀ q ∈ Q, ∃ x : IntLattice r, latticeReal x ∈ C ∧ φ x = q)
    (honto : ∀ x : IntLattice r, latticeReal x ∈ C → φ x ∈ Q) :
    (Q-Q).card ≤ 4^r*Q.card := by
  classical
  let D := Q-Q
  have hhalf (z : D) : ∃ v : IntLattice r,
      (1/2:ℝ) • latticeReal v ∈ C ∧ φ v = z.val := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_sub.mp z.property
    obtain ⟨u,hu,hau⟩ := horigin a ha
    obtain ⟨v,hv,hbv⟩ := horigin b hb
    refine ⟨u-v,?_,?_⟩
    · have he : (1/2:ℝ) • latticeReal (u-v) =
          (1/2:ℝ) • latticeReal u + (1/2:ℝ) • (-latticeReal v) := by
        funext i
        change (1/2:ℝ)*((u i-v i:ℤ):ℝ) = (1/2:ℝ)*(u i:ℝ)+(1/2:ℝ)*(-(v i:ℝ))
        push_cast
        ring
      rw [he]
      exact hc hu (hsym _ hv) (by norm_num) (by norm_num) (by norm_num)
    · rw [map_sub,hau,hbv,hab]
  choose delta hCd hφd using hhalf
  let key (z : D) (i : Fin r) := integerResidue 4 (by decide) (delta z i)
  have hsub (z z0 : D) (he : key z0 = key z) :
      z.val ∈ Q.image (fun q => z0.val+4*q) := by
    have hx (i : Fin r) := int_sub_divmod 4 (by decide) (delta z0 i) (delta z i) (congrFun he i)
    choose u hu using hx
    have hd : delta z-delta z0 = (4:ℤ) • u := by
      funext i
      exact hu i
    have huC : latticeReal u ∈ C := by
      have hh := hc (hCd z) (hsym _ (hCd z0))
        (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      have he' : latticeReal u =
          (1/2:ℝ) • ((1/2:ℝ) • latticeReal (delta z)) +
            (1/2:ℝ) • (-((1/2:ℝ) • latticeReal (delta z0))) := by
        funext i
        have hi : (delta z i:ℝ)-(delta z0 i:ℝ)=4*(u i:ℝ) := by exact_mod_cast hu i
        change (u i:ℝ) =
          (1/2:ℝ)*((1/2:ℝ)*(delta z i:ℝ))+(1/2:ℝ)*(-((1/2:ℝ)*(delta z0 i:ℝ)))
        linarith only [hi]
      exact he'.symm ▸ hh
    have hEq := congrArg φ hd
    rw [map_sub,map_zsmul,hφd,hφd] at hEq
    have hcast : z.val-z0.val=4*φ u := by simpa only [zsmul_eq_mul,Int.cast_id] using hEq
    exact Finset.mem_image.mpr ⟨φ u,honto u huC, by linarith only [hcast]⟩
  have hfiber (k : Fin r → Fin 4) : (D.attach.filter (fun z => key z=k)).card ≤ Q.card := by
    let F := D.attach.filter (fun z => key z=k)
    by_cases hf : F.Nonempty
    · obtain ⟨z0,hz0⟩ := hf
      have h0 : key z0=k := (Finset.mem_filter.mp hz0).2
      calc
        F.card ≤ (Q.image (fun q => z0.val+4*q)).card := by
          apply Finset.card_le_card_of_injOn (fun z : D => z.val)
          · intro z hz
            exact hsub z z0 (h0.trans ((Finset.mem_filter.mp hz).2).symm)
          · intro a _ b _ hab
            exact Subtype.ext hab
        _ ≤ Q.card := Finset.card_image_le
    · have hf0 := Finset.not_nonempty_iff_eq_empty.mp hf
      rw [show D.attach.filter (fun z => key z=k) = F from rfl,hf0,Finset.card_empty]
      exact Nat.zero_le _
  calc
    _ = D.attach.card := by simp [D]
    _ = ∑ k : Fin r → Fin 4, (D.attach.filter (fun z => key z=k)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _k : Fin r → Fin 4, Q.card := Finset.sum_le_sum (fun k _ => hfiber k)
    _ = _ := by simp


/-- The full long-line conclusion: its length t is ≥2 and |Q| ≤ t^r. -/
theorem convex_image_long_arithmetic_progression {r : ℕ}
    (Q : Finset ℤ) (hQ : 2≤Q.card) (C : Set (Fin r → ℝ)) (hc : Convex ℝ C)
    (φ : IntLattice r →+ ℤ)
    (horigin : ∀ q ∈ Q, ∃ x : IntLattice r, latticeReal x ∈ C ∧ φ x = q)
    (honto : ∀ x : IntLattice r, latticeReal x ∈ C → φ x ∈ Q) :
    ∃ (I : Finset ℤ) (a d : ℤ), d≠0 ∧ 2≤I.card ∧ Q.card≤I.card^r ∧
      I=(Finset.range I.card).image (fun i : ℕ => a+(i:ℤ)*d) ∧ I⊆Q := by
  have hr : 0<r := by
    by_contra! h
    have hr0 : r=0 := by omega
    subst r
    have hsub : ∀ q ∈ Q, ∀ q' ∈ Q, q=q' := by
      intro q hq q' hq'
      obtain ⟨x,hx,hφx⟩ := horigin q hq
      obtain ⟨y,hy,hφy⟩ := horigin q' hq'
      have hxy : x=y := by
        funext i
        exact Fin.elim0 i
      rw [←hφx,←hφy,hxy]
    have hh := Finset.card_le_one.mpr hsub
    omega
  have hsome : ∃ l : ℕ, Q.card≤(l+1)^r := by
    refine ⟨Q.card,?_⟩
    have hpow : (Q.card+1)^1 ≤ (Q.card+1)^r :=
      Nat.pow_le_pow_right (by omega) hr
    rw [pow_one] at hpow
    exact (Nat.le_succ Q.card).trans hpow
  let ℓ := Nat.find hsome
  have hℓp : Q.card ≤ (ℓ+1)^r := Nat.find_spec hsome
  have hℓ : 0<ℓ := by
    by_contra! hh
    have hh' : ℓ=0 := by omega
    rw [hh',zero_add,one_pow] at hℓp
    omega
  have hpred : (ℓ-1)+1=ℓ := by omega
  have hmin : ¬ Q.card≤((ℓ-1)+1)^r := Nat.find_min hsome (by omega)
  rw [hpred] at hmin
  obtain ⟨a,d,hd,hsub⟩ :=
    long_line_of_lattice_image hℓ Q C hc φ horigin honto (Nat.lt_of_not_ge hmin)
  let I := (Finset.range (ℓ+1)).image (fun i : ℕ => a+(i:ℤ)*d)
  have hi : Function.Injective (fun i : ℕ => a+(i:ℤ)*d) := by
    intro i j he
    have hh : (i:ℤ)*d=(j:ℤ)*d := add_left_cancel he
    exact_mod_cast mul_right_cancel₀ hd hh
  have hcard : I.card=ℓ+1 := by dsimp [I]; rw [Finset.card_image_of_injective _ hi,Finset.card_range]
  refine ⟨I,a,d,hd,by omega,?_,?_,hsub⟩
  · rwa [hcard]
  · rw [hcard]

end GoldbachWork

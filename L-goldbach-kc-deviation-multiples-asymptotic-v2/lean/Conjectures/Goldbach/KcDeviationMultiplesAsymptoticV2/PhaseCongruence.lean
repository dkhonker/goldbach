import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace GoldbachWork

/-- The frequency-indexed congruences obeyed by every lifted Bohr point.
The real frequencies need not be distinct or form a finite set. -/
def phaseCongruence (Γ : Type) (ν : Γ → ℝ) : AddSubgroup (ℤ × (Γ → ℝ)) := by
  refine { carrier := {p | ∀ γ, ∃ k : ℤ, p.2 γ = ν γ * (p.1:ℝ) + k},
           zero_mem' := (fun _ => ⟨0, by simp⟩), add_mem' := ?_, neg_mem' := ?_ }
  · intro x y hx hy γ
    obtain ⟨a,ha⟩ := hx γ
    obtain ⟨b,hb⟩ := hy γ
    refine ⟨a+b,?_⟩
    change x.2 γ+y.2 γ = ν γ * ((x.1+y.1:ℤ):ℝ)+((a+b:ℤ):ℝ)
    push_cast
    rw [ha,hb]
    ring
  · intro x hx γ
    obtain ⟨a,ha⟩ := hx γ
    refine ⟨-a,?_⟩
    change -x.2 γ = ν γ * ((-x.1:ℤ):ℝ)+((-a:ℤ):ℝ)
    push_cast
    rw [ha]
    ring

/-- The Bohr set expressed with real representatives of its frequencies. -/
def realBohr {Γ : Type} (ν : Γ → ℝ) (eps : ℝ) : Set ℤ :=
  {x | ∀ γ, ∃ k : ℤ, |ν γ*(x:ℝ)+k|≤eps}

/-- Existence of a congruent lift for any Bohr point at the given width. -/
theorem real_bohr_has_lift {Γ : Type} (ν : Γ → ℝ) (eps : ℝ) (x : ℤ)
    (hx : x∈realBohr ν eps) :
    ∃ p : ℤ × (Γ → ℝ), p∈phaseCongruence Γ ν ∧ p.1=x ∧
      ∀ γ, |p.2 γ| ≤ eps := by
  change ∀ γ, ∃ k : ℤ, |ν γ*(x:ℝ)+k|≤eps at hx
  choose c hc using hx
  exact ⟨(x,fun γ => ν γ*(x:ℝ)+c γ), (fun γ => ⟨c γ,rfl⟩), rfl,hc⟩

/-- Every congruent lift inside a box projects into the matching Bohr set. -/
theorem cong_lift_projects_bohr {Γ : Type} (ν : Γ → ℝ) (eps : ℝ)
    (p : ℤ × (Γ → ℝ)) (hp : p∈phaseCongruence Γ ν) (hbox : ∀ γ, |p.2 γ|≤eps) :
    p.1 ∈ realBohr ν eps := by
  intro γ
  obtain ⟨k,hk⟩ := hp γ
  exact ⟨k,hk ▸ hbox γ⟩

/-- Two congruent lifts in the centered open half-unit box with the same
integer coordinate coincide, including for an infinite spectrum. -/
theorem narrow_lift_proj_injective {Γ : Type} (ν : Γ → ℝ)
    (p q : ℤ × (Γ → ℝ)) (hp : p∈phaseCongruence Γ ν) (hq : q∈phaseCongruence Γ ν)
    (hbp : ∀ γ, |p.2 γ| < 1/2) (hbq : ∀ γ, |q.2 γ| < 1/2)
    (hfst : p.1=q.1) : p=q := by
  refine Prod.ext hfst (funext fun γ => ?_)
  obtain ⟨a,ha⟩ := hp γ
  obtain ⟨b,hb⟩ := hq γ
  rw [hfst] at ha
  have hdiff : p.2 γ-q.2 γ = (a:ℝ)-(b:ℝ) := by linarith only [ha,hb]
  have habs := abs_lt.mp (hbp γ)
  have hbbs := abs_lt.mp (hbq γ)
  have hupper : (a:ℝ)-(b:ℝ) < 1 := by linarith only [hdiff,habs.2,hbbs.1]
  have hlower : -1 < (a:ℝ)-(b:ℝ) := by linarith only [hdiff,habs.1,hbbs.2]
  have hu' : a-b<1 := by exact_mod_cast hupper
  have hl' : -1<a-b := by exact_mod_cast hlower
  have hab : a=b := by omega
  rw [ha,hb,hab]

end GoldbachWork

module
public import SideProfile.DirectSound
public import SideProfile.ProfileFormula
@[expose] public section
open GoldbachEnergy
namespace ScaledGrid
/-- A previously certified arithmetic tape proves a bound at any interior node,
not only the original terminal node whose application hardcodes 0.315. -/
theorem direct_upper_at_node {tape : Nat → Step} {v : Nat → Int} {w : Nat → Witness}
    {n ne na : Nat} {e a : Nat → Entry}
    (he : ∀ i, i<ne → ExpEntry (e i)) (ha : ∀ i, i<na → AtanEntry (a i))
    (ok : Checked (directTest tape v w e a ne na) 0 n) (j : Nat) (hj : j<n)
    (expr : MathExpr) (shape : expression tape j=expr) :
    expr.real (fun i => val (v i)) ≤ val ((directNode tape v w j).b.hi) := by
  let pool := directNode tape v w
  have good (i : Nat) (hi : i<n) := Bool.and_eq_true_iff.mp (ok i (Nat.zero_le _) hi)
  have bound := (table_holds pool e a (fun i hi => checked_refs _ he ha (good i hi).2)
    (fun i _ hi => (good i hi).1) j hj).2
  rw [←shape,direct_value tape v w j]
  exact bound
#print axioms direct_upper_at_node
end ScaledGrid

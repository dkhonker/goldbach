module
public import ExtractProfileNode
public import SideProfile.ProfileFormula
@[expose] public section
open ScaledGrid GoldbachEnergy GoldbachEnergy.MathExpr
namespace R32S0Four
/-- Extract a reusable interval for the spectral box itself.  This inner result
does not change when the height band or rational approximation order changes. -/
theorem boxed_from_certified_interior {tape : Nat → Step} {v : Nat → Int} {w : Nat → Witness}
    {n ne na : Nat} {e a : Nat → Entry}
    (he : ∀ i, i<ne → ExpEntry (e i)) (ha : ∀ i, i<na → AtanEntry (a i))
    (ok : Checked (directTest tape v w e a ne na) 0 n) (j : Nat) (hj : j<n)
    (m Q : ℕ) (lz : Bool)
    (shape : expression tape j=profileExpr m (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) lz false)
    (hq : val (v 4)=Q) (hl : 0≤val (v 7)) (hr : 0<val (v 8))
    (hh : 0≤val (v 5)) (hw : 0≤val (v 6)) (hz : lz=true ↔ val (v 7)=0)
    (cap : Int) (hk : (directNode tape v w j).b.hi≤cap*scale) :
    boxProfile Q m (val (v 5)) (val (v 6)) (val (v 7)) (val (v 8)) ≤ (cap:ℝ) := by
  have h:=direct_upper_at_node he ha ok j hj _ shape
  have hs:=profileExpr_real (fun k => val (v k)) m Q (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8)
    lz false hq hl hr.le hh hw hz (by simp [MathExpr.real,hr.ne'])
  rw [hs] at h
  apply h.trans
  unfold val
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)]
  exact_mod_cast hk
#print axioms boxed_from_certified_interior
end R32S0Four

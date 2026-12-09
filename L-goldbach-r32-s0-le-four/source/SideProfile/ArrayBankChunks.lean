module
public import SideProfile.ScaledData
@[expose] public section
namespace ScaledGrid
def sampleIndexPass {α : Type} (a : Array α) (f : α → Bool) (i : Nat) : Bool :=
  if h : i < a.size then f a[i] else true
theorem all_of_checked_indices {α : Type} (a : Array α) (f : α → Bool)
    (h : Checked (sampleIndexPass a f) 0 a.size) : a.all f = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  simpa [sampleIndexPass,hi] using h i (Nat.zero_le i) hi
end ScaledGrid

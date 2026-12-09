module

public import SideTail.TotientGridPart04

@[expose] public section
namespace GoldbachEnergy
theorem phi_ratio (n : Nat) (h : 2331 ≤ n) : 120*n < n.totient^2 := all_totient (fun m h1 h2 => TailGrid.grid1x1166 m h1 (by omega)) n h
#print axioms phi_ratio
end GoldbachEnergy

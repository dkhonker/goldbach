module
public import SideProfile.ProfileNumbers
@[expose] public section
open GoldbachEnergy
namespace GoldbachEnergy.Profile
def Near426Price (q₀:ℝ) (Q:ℕ) (p:Piece) :=
  profilePrice 42.6 46.052 30 q₀ Q p.cells ((p.radius:ℝ)/p.cells) p.width (point p.low) (point p.high)≤0.69
end GoldbachEnergy.Profile

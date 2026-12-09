import NarrowWindowGlue
import Narrow13Anchors000
import Narrow13Anchors001
import Narrow13Anchors002
namespace R32S0Four.Narrow13
theorem window : WindowThrough 4294967296 10000000000000 := by
  have h0 := window_small 4294967296
  have h1 := Narrow13Anchors000.step h0
  have h2 := Narrow13Anchors001.step h1
  have h3 := Narrow13Anchors002.step h2
  intro n ho h7 hh
  exact h3 n ho h7 (hh.trans (by decide))
theorem literal_four_through_10000000000000 : ∀ n : ℕ, 2≤n → n≤10000000000000 → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l, p=0 ∨ p.Prime) ∧ l.sum=n := four_of_narrow_window window
#print axioms literal_four_through_10000000000000
end R32S0Four.Narrow13

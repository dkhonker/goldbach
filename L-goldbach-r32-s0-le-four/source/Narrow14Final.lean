import Narrow13Final
import Narrow14Anchors000
import Narrow14Anchors001
import Narrow14Anchors002
import Narrow14Anchors003
import Narrow14Anchors004
import Narrow14Anchors005
import Narrow14Anchors006
import Narrow14Anchors007
import Narrow14Anchors008
import Narrow14Anchors009
import Narrow14Anchors010
import Narrow14Anchors011
import Narrow14Anchors012
import Narrow14Anchors013
import Narrow14Anchors014
import Narrow14Anchors015
import Narrow14Anchors016
import Narrow14Anchors017
import Narrow14Anchors018
import Narrow14Anchors019
import Narrow14Anchors020
import Narrow14Anchors021
namespace R32S0Four.Narrow14
theorem window : WindowThrough 4294967296 100000000000000 := by
  have h0 := Narrow13.window
  have h1 := Narrow14Anchors000.step h0
  have h2 := Narrow14Anchors001.step h1
  have h3 := Narrow14Anchors002.step h2
  have h4 := Narrow14Anchors003.step h3
  have h5 := Narrow14Anchors004.step h4
  have h6 := Narrow14Anchors005.step h5
  have h7 := Narrow14Anchors006.step h6
  have h8 := Narrow14Anchors007.step h7
  have h9 := Narrow14Anchors008.step h8
  have h10 := Narrow14Anchors009.step h9
  have h11 := Narrow14Anchors010.step h10
  have h12 := Narrow14Anchors011.step h11
  have h13 := Narrow14Anchors012.step h12
  have h14 := Narrow14Anchors013.step h13
  have h15 := Narrow14Anchors014.step h14
  have h16 := Narrow14Anchors015.step h15
  have h17 := Narrow14Anchors016.step h16
  have h18 := Narrow14Anchors017.step h17
  have h19 := Narrow14Anchors018.step h18
  have h20 := Narrow14Anchors019.step h19
  have h21 := Narrow14Anchors020.step h20
  have h22 := Narrow14Anchors021.step h21
  intro n ho h7 hh
  exact h22 n ho h7 (hh.trans (by decide))
theorem literal_four_through_100000000000000 : ∀ n : ℕ, 2≤n → n≤100000000000000 → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l, p=0 ∨ p.Prime) ∧ l.sum=n := four_of_narrow_window window
#print axioms literal_four_through_100000000000000
end R32S0Four.Narrow14

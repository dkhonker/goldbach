import Narrow15Final
import Narrow16Anchors000
import Narrow16Anchors001
import Narrow16Anchors002
import Narrow16Anchors003
import Narrow16Anchors004
import Narrow16Anchors005
import Narrow16Anchors006
import Narrow16Anchors007
import Narrow16Anchors008
import Narrow16Anchors009
import Narrow16Anchors010
import Narrow16Anchors011
import Narrow16Anchors012
import Narrow16Anchors013
import Narrow16Anchors014
import Narrow16Anchors015
import Narrow16Anchors016
import Narrow16Anchors017
import Narrow16Anchors018
import Narrow16Anchors019
import Narrow16Anchors020
import Narrow16Anchors021
import Narrow16Anchors022
import Narrow16Anchors023
import Narrow16Anchors024
import Narrow16Anchors025
import Narrow16Anchors026
import Narrow16Anchors027
import Narrow16Anchors028
import Narrow16Anchors029
import Narrow16Anchors030
import Narrow16Anchors031
import Narrow16Anchors032
import Narrow16Anchors033
import Narrow16Anchors034
import Narrow16Anchors035
import Narrow16Anchors036
import Narrow16Anchors037
import Narrow16Anchors038
import Narrow16Anchors039
import Narrow16Anchors040
import Narrow16Anchors041
import Narrow16Anchors042
import Narrow16Anchors043
import Narrow16Anchors044
import Narrow16Anchors045
import Narrow16Anchors046
import Narrow16Anchors047
import Narrow16Anchors048
import Narrow16Anchors049
import Narrow16Anchors050
import Narrow16Anchors051
import Narrow16Anchors052
import Narrow16Anchors053
import Narrow16Anchors054
import Narrow16Anchors055
import Narrow16Anchors056
import Narrow16Anchors057
import Narrow16Anchors058
import Narrow16Anchors059
import Narrow16Anchors060
import Narrow16Anchors061
namespace R32S0Four.Narrow16
theorem window : WindowThrough 4294967296 1225000000000000 := by
  have h0 := Narrow15.window
  have h1 := Narrow16Anchors000.step h0
  have h2 := Narrow16Anchors001.step h1
  have h3 := Narrow16Anchors002.step h2
  have h4 := Narrow16Anchors003.step h3
  have h5 := Narrow16Anchors004.step h4
  have h6 := Narrow16Anchors005.step h5
  have h7 := Narrow16Anchors006.step h6
  have h8 := Narrow16Anchors007.step h7
  have h9 := Narrow16Anchors008.step h8
  have h10 := Narrow16Anchors009.step h9
  have h11 := Narrow16Anchors010.step h10
  have h12 := Narrow16Anchors011.step h11
  have h13 := Narrow16Anchors012.step h12
  have h14 := Narrow16Anchors013.step h13
  have h15 := Narrow16Anchors014.step h14
  have h16 := Narrow16Anchors015.step h15
  have h17 := Narrow16Anchors016.step h16
  have h18 := Narrow16Anchors017.step h17
  have h19 := Narrow16Anchors018.step h18
  have h20 := Narrow16Anchors019.step h19
  have h21 := Narrow16Anchors020.step h20
  have h22 := Narrow16Anchors021.step h21
  have h23 := Narrow16Anchors022.step h22
  have h24 := Narrow16Anchors023.step h23
  have h25 := Narrow16Anchors024.step h24
  have h26 := Narrow16Anchors025.step h25
  have h27 := Narrow16Anchors026.step h26
  have h28 := Narrow16Anchors027.step h27
  have h29 := Narrow16Anchors028.step h28
  have h30 := Narrow16Anchors029.step h29
  have h31 := Narrow16Anchors030.step h30
  have h32 := Narrow16Anchors031.step h31
  have h33 := Narrow16Anchors032.step h32
  have h34 := Narrow16Anchors033.step h33
  have h35 := Narrow16Anchors034.step h34
  have h36 := Narrow16Anchors035.step h35
  have h37 := Narrow16Anchors036.step h36
  have h38 := Narrow16Anchors037.step h37
  have h39 := Narrow16Anchors038.step h38
  have h40 := Narrow16Anchors039.step h39
  have h41 := Narrow16Anchors040.step h40
  have h42 := Narrow16Anchors041.step h41
  have h43 := Narrow16Anchors042.step h42
  have h44 := Narrow16Anchors043.step h43
  have h45 := Narrow16Anchors044.step h44
  have h46 := Narrow16Anchors045.step h45
  have h47 := Narrow16Anchors046.step h46
  have h48 := Narrow16Anchors047.step h47
  have h49 := Narrow16Anchors048.step h48
  have h50 := Narrow16Anchors049.step h49
  have h51 := Narrow16Anchors050.step h50
  have h52 := Narrow16Anchors051.step h51
  have h53 := Narrow16Anchors052.step h52
  have h54 := Narrow16Anchors053.step h53
  have h55 := Narrow16Anchors054.step h54
  have h56 := Narrow16Anchors055.step h55
  have h57 := Narrow16Anchors056.step h56
  have h58 := Narrow16Anchors057.step h57
  have h59 := Narrow16Anchors058.step h58
  have h60 := Narrow16Anchors059.step h59
  have h61 := Narrow16Anchors060.step h60
  have h62 := Narrow16Anchors061.step h61
  intro n ho h7 hh
  exact h62 n ho h7 (hh.trans (by decide))
theorem literal_four_through_1225000000000000 : ∀ n : ℕ, 2≤n → n≤1225000000000000 → ∃ l : List ℕ, l.length≤4 ∧ (∀ p∈l, p=0 ∨ p.Prime) ∧ l.sum=n := four_of_narrow_window window
#print axioms literal_four_through_1225000000000000
end R32S0Four.Narrow16

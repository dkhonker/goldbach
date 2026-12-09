module

public import SideTail.Budget

@[expose] public section
namespace GoldbachEnergy.LowerDenominators
theorem step {p m u w v : Nat} (hp : p.Prime) (he : p*m=u) (hm : m.totient=w)
    (hv : timesPhi p m w = v) : u.totient = v := by
  rw [← he, ← timesPhi_eq hp, hm, hv]
theorem phi1 : Nat.totient 1=1 := Nat.totient_one
def Covered (lo hi : ℕ) := ∀ k, lo ≤ k → k < hi → 99*k < k.totient^2
theorem one {i : ℕ} (h : 99*i < i.totient^2) : Covered i (i+1) := by
  intro j hlo hhi; have e : j=i := by omega
  exact e ▸ h
theorem join {a b c : ℕ} (h : Covered a b) (h' : Covered b c) : Covered a c := by
  intro j hlo hhi; by_cases hj : j < b
  · exact h j hlo hj
  · exact h' j (by omega) hhi
theorem phi7 : Nat.totient 7 = 6 := step (p := 7) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi35 : Nat.totient 35 = 24 := step (p := 5) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi175 : Nat.totient 175 = 120 := step (p := 5) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi525 : Nat.totient 525 = 240 := step (p := 3) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem phi1050 : Nat.totient 1050 = 240 := step (p := 2) (m := 525) (by decide +kernel) (by decide) phi525 (by decide +kernel)
theorem phi2100 : Nat.totient 2100 = 480 := step (p := 2) (m := 1050) (by decide +kernel) (by decide) phi1050 (by decide +kernel)
theorem c2100 : Covered 2100 2101 := one (i := 2100) (by rw [phi2100]; decide)
theorem phi191 : Nat.totient 191 = 190 := step (p := 191) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2101 : Nat.totient 2101 = 1900 := step (p := 11) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem c2101 : Covered 2101 2102 := one (i := 2101) (by rw [phi2101]; decide)
theorem phi1051 : Nat.totient 1051 = 1050 := step (p := 1051) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2102 : Nat.totient 2102 = 1050 := step (p := 2) (m := 1051) (by decide +kernel) (by decide) phi1051 (by decide +kernel)
theorem c2102 : Covered 2102 2103 := one (i := 2102) (by rw [phi2102]; decide)
theorem j2101x2103 : Covered 2101 2103 := join c2101 c2102
theorem j2100x2103 : Covered 2100 2103 := join c2100 j2101x2103
theorem phi701 : Nat.totient 701 = 700 := step (p := 701) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2103 : Nat.totient 2103 = 1400 := step (p := 3) (m := 701) (by decide +kernel) (by decide) phi701 (by decide +kernel)
theorem c2103 : Covered 2103 2104 := one (i := 2103) (by rw [phi2103]; decide)
theorem phi263 : Nat.totient 263 = 262 := step (p := 263) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi526 : Nat.totient 526 = 262 := step (p := 2) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem phi1052 : Nat.totient 1052 = 524 := step (p := 2) (m := 526) (by decide +kernel) (by decide) phi526 (by decide +kernel)
theorem phi2104 : Nat.totient 2104 = 1048 := step (p := 2) (m := 1052) (by decide +kernel) (by decide) phi1052 (by decide +kernel)
theorem c2104 : Covered 2104 2105 := one (i := 2104) (by rw [phi2104]; decide)
theorem j2103x2105 : Covered 2103 2105 := join c2103 c2104
theorem phi421 : Nat.totient 421 = 420 := step (p := 421) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2105 : Nat.totient 2105 = 1680 := step (p := 5) (m := 421) (by decide +kernel) (by decide) phi421 (by decide +kernel)
theorem c2105 : Covered 2105 2106 := one (i := 2105) (by rw [phi2105]; decide)
theorem phi13 : Nat.totient 13 = 12 := step (p := 13) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi39 : Nat.totient 39 = 24 := step (p := 3) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi117 : Nat.totient 117 = 72 := step (p := 3) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem phi351 : Nat.totient 351 = 216 := step (p := 3) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem phi1053 : Nat.totient 1053 = 648 := step (p := 3) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
theorem phi2106 : Nat.totient 2106 = 648 := step (p := 2) (m := 1053) (by decide +kernel) (by decide) phi1053 (by decide +kernel)
theorem c2106 : Covered 2106 2107 := one (i := 2106) (by rw [phi2106]; decide)
theorem j2105x2107 : Covered 2105 2107 := join c2105 c2106
theorem j2103x2107 : Covered 2103 2107 := join j2103x2105 j2105x2107
theorem j2100x2107 : Covered 2100 2107 := join j2100x2103 j2103x2107
theorem phi43 : Nat.totient 43 = 42 := step (p := 43) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi301 : Nat.totient 301 = 252 := step (p := 7) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi2107 : Nat.totient 2107 = 1764 := step (p := 7) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
theorem c2107 : Covered 2107 2108 := one (i := 2107) (by rw [phi2107]; decide)
theorem phi31 : Nat.totient 31 = 30 := step (p := 31) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi527 : Nat.totient 527 = 480 := step (p := 17) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1054 : Nat.totient 1054 = 480 := step (p := 2) (m := 527) (by decide +kernel) (by decide) phi527 (by decide +kernel)
theorem phi2108 : Nat.totient 2108 = 960 := step (p := 2) (m := 1054) (by decide +kernel) (by decide) phi1054 (by decide +kernel)
theorem c2108 : Covered 2108 2109 := one (i := 2108) (by rw [phi2108]; decide)
theorem phi37 : Nat.totient 37 = 36 := step (p := 37) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi703 : Nat.totient 703 = 648 := step (p := 19) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2109 : Nat.totient 2109 = 1296 := step (p := 3) (m := 703) (by decide +kernel) (by decide) phi703 (by decide +kernel)
theorem c2109 : Covered 2109 2110 := one (i := 2109) (by rw [phi2109]; decide)
theorem j2108x2110 : Covered 2108 2110 := join c2108 c2109
theorem j2107x2110 : Covered 2107 2110 := join c2107 j2108x2110
theorem phi211 : Nat.totient 211 = 210 := step (p := 211) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1055 : Nat.totient 1055 = 840 := step (p := 5) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi2110 : Nat.totient 2110 = 840 := step (p := 2) (m := 1055) (by decide +kernel) (by decide) phi1055 (by decide +kernel)
theorem c2110 : Covered 2110 2111 := one (i := 2110) (by rw [phi2110]; decide)
theorem phi2111 : Nat.totient 2111 = 2110 := step (p := 2111) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2111 : Covered 2111 2112 := one (i := 2111) (by rw [phi2111]; decide)
theorem j2110x2112 : Covered 2110 2112 := join c2110 c2111
theorem phi11 : Nat.totient 11 = 10 := step (p := 11) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi33 : Nat.totient 33 = 20 := step (p := 3) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi66 : Nat.totient 66 = 20 := step (p := 2) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
theorem phi132 : Nat.totient 132 = 40 := step (p := 2) (m := 66) (by decide +kernel) (by decide) phi66 (by decide +kernel)
theorem phi264 : Nat.totient 264 = 80 := step (p := 2) (m := 132) (by decide +kernel) (by decide) phi132 (by decide +kernel)
theorem phi528 : Nat.totient 528 = 160 := step (p := 2) (m := 264) (by decide +kernel) (by decide) phi264 (by decide +kernel)
theorem phi1056 : Nat.totient 1056 = 320 := step (p := 2) (m := 528) (by decide +kernel) (by decide) phi528 (by decide +kernel)
theorem phi2112 : Nat.totient 2112 = 640 := step (p := 2) (m := 1056) (by decide +kernel) (by decide) phi1056 (by decide +kernel)
theorem c2112 : Covered 2112 2113 := one (i := 2112) (by rw [phi2112]; decide)
theorem phi2113 : Nat.totient 2113 = 2112 := step (p := 2113) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2113 : Covered 2113 2114 := one (i := 2113) (by rw [phi2113]; decide)
theorem j2112x2114 : Covered 2112 2114 := join c2112 c2113
theorem j2110x2114 : Covered 2110 2114 := join j2110x2112 j2112x2114
theorem j2107x2114 : Covered 2107 2114 := join j2107x2110 j2110x2114
theorem j2100x2114 : Covered 2100 2114 := join j2100x2107 j2107x2114
theorem phi151 : Nat.totient 151 = 150 := step (p := 151) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1057 : Nat.totient 1057 = 900 := step (p := 7) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi2114 : Nat.totient 2114 = 900 := step (p := 2) (m := 1057) (by decide +kernel) (by decide) phi1057 (by decide +kernel)
theorem c2114 : Covered 2114 2115 := one (i := 2114) (by rw [phi2114]; decide)
theorem phi47 : Nat.totient 47 = 46 := step (p := 47) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi235 : Nat.totient 235 = 184 := step (p := 5) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi705 : Nat.totient 705 = 368 := step (p := 3) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
theorem phi2115 : Nat.totient 2115 = 1104 := step (p := 3) (m := 705) (by decide +kernel) (by decide) phi705 (by decide +kernel)
theorem c2115 : Covered 2115 2116 := one (i := 2115) (by rw [phi2115]; decide)
theorem phi23 : Nat.totient 23 = 22 := step (p := 23) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi529 : Nat.totient 529 = 506 := step (p := 23) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi1058 : Nat.totient 1058 = 506 := step (p := 2) (m := 529) (by decide +kernel) (by decide) phi529 (by decide +kernel)
theorem phi2116 : Nat.totient 2116 = 1012 := step (p := 2) (m := 1058) (by decide +kernel) (by decide) phi1058 (by decide +kernel)
theorem c2116 : Covered 2116 2117 := one (i := 2116) (by rw [phi2116]; decide)
theorem j2115x2117 : Covered 2115 2117 := join c2115 c2116
theorem j2114x2117 : Covered 2114 2117 := join c2114 j2115x2117
theorem phi73 : Nat.totient 73 = 72 := step (p := 73) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2117 : Nat.totient 2117 = 2016 := step (p := 29) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem c2117 : Covered 2117 2118 := one (i := 2117) (by rw [phi2117]; decide)
theorem phi353 : Nat.totient 353 = 352 := step (p := 353) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1059 : Nat.totient 1059 = 704 := step (p := 3) (m := 353) (by decide +kernel) (by decide) phi353 (by decide +kernel)
theorem phi2118 : Nat.totient 2118 = 704 := step (p := 2) (m := 1059) (by decide +kernel) (by decide) phi1059 (by decide +kernel)
theorem c2118 : Covered 2118 2119 := one (i := 2118) (by rw [phi2118]; decide)
theorem j2117x2119 : Covered 2117 2119 := join c2117 c2118
theorem phi163 : Nat.totient 163 = 162 := step (p := 163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2119 : Nat.totient 2119 = 1944 := step (p := 13) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem c2119 : Covered 2119 2120 := one (i := 2119) (by rw [phi2119]; decide)
theorem phi53 : Nat.totient 53 = 52 := step (p := 53) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi265 : Nat.totient 265 = 208 := step (p := 5) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi530 : Nat.totient 530 = 208 := step (p := 2) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
theorem phi1060 : Nat.totient 1060 = 416 := step (p := 2) (m := 530) (by decide +kernel) (by decide) phi530 (by decide +kernel)
theorem phi2120 : Nat.totient 2120 = 832 := step (p := 2) (m := 1060) (by decide +kernel) (by decide) phi1060 (by decide +kernel)
theorem c2120 : Covered 2120 2121 := one (i := 2120) (by rw [phi2120]; decide)
theorem j2119x2121 : Covered 2119 2121 := join c2119 c2120
theorem j2117x2121 : Covered 2117 2121 := join j2117x2119 j2119x2121
theorem j2114x2121 : Covered 2114 2121 := join j2114x2117 j2117x2121
theorem phi101 : Nat.totient 101 = 100 := step (p := 101) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi707 : Nat.totient 707 = 600 := step (p := 7) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi2121 : Nat.totient 2121 = 1200 := step (p := 3) (m := 707) (by decide +kernel) (by decide) phi707 (by decide +kernel)
theorem c2121 : Covered 2121 2122 := one (i := 2121) (by rw [phi2121]; decide)
theorem phi1061 : Nat.totient 1061 = 1060 := step (p := 1061) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2122 : Nat.totient 2122 = 1060 := step (p := 2) (m := 1061) (by decide +kernel) (by decide) phi1061 (by decide +kernel)
theorem c2122 : Covered 2122 2123 := one (i := 2122) (by rw [phi2122]; decide)
theorem phi193 : Nat.totient 193 = 192 := step (p := 193) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2123 : Nat.totient 2123 = 1920 := step (p := 11) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem c2123 : Covered 2123 2124 := one (i := 2123) (by rw [phi2123]; decide)
theorem j2122x2124 : Covered 2122 2124 := join c2122 c2123
theorem j2121x2124 : Covered 2121 2124 := join c2121 j2122x2124
theorem phi59 : Nat.totient 59 = 58 := step (p := 59) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi177 : Nat.totient 177 = 116 := step (p := 3) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi531 : Nat.totient 531 = 348 := step (p := 3) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem phi1062 : Nat.totient 1062 = 348 := step (p := 2) (m := 531) (by decide +kernel) (by decide) phi531 (by decide +kernel)
theorem phi2124 : Nat.totient 2124 = 696 := step (p := 2) (m := 1062) (by decide +kernel) (by decide) phi1062 (by decide +kernel)
theorem c2124 : Covered 2124 2125 := one (i := 2124) (by rw [phi2124]; decide)
theorem phi17 : Nat.totient 17 = 16 := step (p := 17) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi85 : Nat.totient 85 = 64 := step (p := 5) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi425 : Nat.totient 425 = 320 := step (p := 5) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi2125 : Nat.totient 2125 = 1600 := step (p := 5) (m := 425) (by decide +kernel) (by decide) phi425 (by decide +kernel)
theorem c2125 : Covered 2125 2126 := one (i := 2125) (by rw [phi2125]; decide)
theorem j2124x2126 : Covered 2124 2126 := join c2124 c2125
theorem phi1063 : Nat.totient 1063 = 1062 := step (p := 1063) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2126 : Nat.totient 2126 = 1062 := step (p := 2) (m := 1063) (by decide +kernel) (by decide) phi1063 (by decide +kernel)
theorem c2126 : Covered 2126 2127 := one (i := 2126) (by rw [phi2126]; decide)
theorem phi709 : Nat.totient 709 = 708 := step (p := 709) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2127 : Nat.totient 2127 = 1416 := step (p := 3) (m := 709) (by decide +kernel) (by decide) phi709 (by decide +kernel)
theorem c2127 : Covered 2127 2128 := one (i := 2127) (by rw [phi2127]; decide)
theorem j2126x2128 : Covered 2126 2128 := join c2126 c2127
theorem j2124x2128 : Covered 2124 2128 := join j2124x2126 j2126x2128
theorem j2121x2128 : Covered 2121 2128 := join j2121x2124 j2124x2128
theorem j2114x2128 : Covered 2114 2128 := join j2114x2121 j2121x2128
theorem j2100x2128 : Covered 2100 2128 := join j2100x2114 j2114x2128
theorem phi19 : Nat.totient 19 = 18 := step (p := 19) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi133 : Nat.totient 133 = 108 := step (p := 7) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi266 : Nat.totient 266 = 108 := step (p := 2) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi532 : Nat.totient 532 = 216 := step (p := 2) (m := 266) (by decide +kernel) (by decide) phi266 (by decide +kernel)
theorem phi1064 : Nat.totient 1064 = 432 := step (p := 2) (m := 532) (by decide +kernel) (by decide) phi532 (by decide +kernel)
theorem phi2128 : Nat.totient 2128 = 864 := step (p := 2) (m := 1064) (by decide +kernel) (by decide) phi1064 (by decide +kernel)
theorem c2128 : Covered 2128 2129 := one (i := 2128) (by rw [phi2128]; decide)
theorem phi2129 : Nat.totient 2129 = 2128 := step (p := 2129) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2129 : Covered 2129 2130 := one (i := 2129) (by rw [phi2129]; decide)
theorem phi71 : Nat.totient 71 = 70 := step (p := 71) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi355 : Nat.totient 355 = 280 := step (p := 5) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi1065 : Nat.totient 1065 = 560 := step (p := 3) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem phi2130 : Nat.totient 2130 = 560 := step (p := 2) (m := 1065) (by decide +kernel) (by decide) phi1065 (by decide +kernel)
theorem c2130 : Covered 2130 2131 := one (i := 2130) (by rw [phi2130]; decide)
theorem j2129x2131 : Covered 2129 2131 := join c2129 c2130
theorem j2128x2131 : Covered 2128 2131 := join c2128 j2129x2131
theorem phi2131 : Nat.totient 2131 = 2130 := step (p := 2131) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2131 : Covered 2131 2132 := one (i := 2131) (by rw [phi2131]; decide)
theorem phi41 : Nat.totient 41 = 40 := step (p := 41) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi533 : Nat.totient 533 = 480 := step (p := 13) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1066 : Nat.totient 1066 = 480 := step (p := 2) (m := 533) (by decide +kernel) (by decide) phi533 (by decide +kernel)
theorem phi2132 : Nat.totient 2132 = 960 := step (p := 2) (m := 1066) (by decide +kernel) (by decide) phi1066 (by decide +kernel)
theorem c2132 : Covered 2132 2133 := one (i := 2132) (by rw [phi2132]; decide)
theorem j2131x2133 : Covered 2131 2133 := join c2131 c2132
theorem phi79 : Nat.totient 79 = 78 := step (p := 79) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi237 : Nat.totient 237 = 156 := step (p := 3) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi711 : Nat.totient 711 = 468 := step (p := 3) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem phi2133 : Nat.totient 2133 = 1404 := step (p := 3) (m := 711) (by decide +kernel) (by decide) phi711 (by decide +kernel)
theorem c2133 : Covered 2133 2134 := one (i := 2133) (by rw [phi2133]; decide)
theorem phi97 : Nat.totient 97 = 96 := step (p := 97) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1067 : Nat.totient 1067 = 960 := step (p := 11) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi2134 : Nat.totient 2134 = 960 := step (p := 2) (m := 1067) (by decide +kernel) (by decide) phi1067 (by decide +kernel)
theorem c2134 : Covered 2134 2135 := one (i := 2134) (by rw [phi2134]; decide)
theorem j2133x2135 : Covered 2133 2135 := join c2133 c2134
theorem j2131x2135 : Covered 2131 2135 := join j2131x2133 j2133x2135
theorem j2128x2135 : Covered 2128 2135 := join j2128x2131 j2131x2135
theorem phi61 : Nat.totient 61 = 60 := step (p := 61) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi427 : Nat.totient 427 = 360 := step (p := 7) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi2135 : Nat.totient 2135 = 1440 := step (p := 5) (m := 427) (by decide +kernel) (by decide) phi427 (by decide +kernel)
theorem c2135 : Covered 2135 2136 := one (i := 2135) (by rw [phi2135]; decide)
theorem phi89 : Nat.totient 89 = 88 := step (p := 89) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi267 : Nat.totient 267 = 176 := step (p := 3) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi534 : Nat.totient 534 = 176 := step (p := 2) (m := 267) (by decide +kernel) (by decide) phi267 (by decide +kernel)
theorem phi1068 : Nat.totient 1068 = 352 := step (p := 2) (m := 534) (by decide +kernel) (by decide) phi534 (by decide +kernel)
theorem phi2136 : Nat.totient 2136 = 704 := step (p := 2) (m := 1068) (by decide +kernel) (by decide) phi1068 (by decide +kernel)
theorem c2136 : Covered 2136 2137 := one (i := 2136) (by rw [phi2136]; decide)
theorem phi2137 : Nat.totient 2137 = 2136 := step (p := 2137) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2137 : Covered 2137 2138 := one (i := 2137) (by rw [phi2137]; decide)
theorem j2136x2138 : Covered 2136 2138 := join c2136 c2137
theorem j2135x2138 : Covered 2135 2138 := join c2135 j2136x2138
theorem phi1069 : Nat.totient 1069 = 1068 := step (p := 1069) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2138 : Nat.totient 2138 = 1068 := step (p := 2) (m := 1069) (by decide +kernel) (by decide) phi1069 (by decide +kernel)
theorem c2138 : Covered 2138 2139 := one (i := 2138) (by rw [phi2138]; decide)
theorem phi713 : Nat.totient 713 = 660 := step (p := 23) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi2139 : Nat.totient 2139 = 1320 := step (p := 3) (m := 713) (by decide +kernel) (by decide) phi713 (by decide +kernel)
theorem c2139 : Covered 2139 2140 := one (i := 2139) (by rw [phi2139]; decide)
theorem j2138x2140 : Covered 2138 2140 := join c2138 c2139
theorem phi107 : Nat.totient 107 = 106 := step (p := 107) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi535 : Nat.totient 535 = 424 := step (p := 5) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi1070 : Nat.totient 1070 = 424 := step (p := 2) (m := 535) (by decide +kernel) (by decide) phi535 (by decide +kernel)
theorem phi2140 : Nat.totient 2140 = 848 := step (p := 2) (m := 1070) (by decide +kernel) (by decide) phi1070 (by decide +kernel)
theorem c2140 : Covered 2140 2141 := one (i := 2140) (by rw [phi2140]; decide)
theorem phi2141 : Nat.totient 2141 = 2140 := step (p := 2141) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2141 : Covered 2141 2142 := one (i := 2141) (by rw [phi2141]; decide)
theorem j2140x2142 : Covered 2140 2142 := join c2140 c2141
theorem j2138x2142 : Covered 2138 2142 := join j2138x2140 j2140x2142
theorem j2135x2142 : Covered 2135 2142 := join j2135x2138 j2138x2142
theorem j2128x2142 : Covered 2128 2142 := join j2128x2135 j2135x2142
theorem phi119 : Nat.totient 119 = 96 := step (p := 7) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi357 : Nat.totient 357 = 192 := step (p := 3) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi1071 : Nat.totient 1071 = 576 := step (p := 3) (m := 357) (by decide +kernel) (by decide) phi357 (by decide +kernel)
theorem phi2142 : Nat.totient 2142 = 576 := step (p := 2) (m := 1071) (by decide +kernel) (by decide) phi1071 (by decide +kernel)
theorem c2142 : Covered 2142 2143 := one (i := 2142) (by rw [phi2142]; decide)
theorem phi2143 : Nat.totient 2143 = 2142 := step (p := 2143) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2143 : Covered 2143 2144 := one (i := 2143) (by rw [phi2143]; decide)
theorem phi67 : Nat.totient 67 = 66 := step (p := 67) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi134 : Nat.totient 134 = 66 := step (p := 2) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi268 : Nat.totient 268 = 132 := step (p := 2) (m := 134) (by decide +kernel) (by decide) phi134 (by decide +kernel)
theorem phi536 : Nat.totient 536 = 264 := step (p := 2) (m := 268) (by decide +kernel) (by decide) phi268 (by decide +kernel)
theorem phi1072 : Nat.totient 1072 = 528 := step (p := 2) (m := 536) (by decide +kernel) (by decide) phi536 (by decide +kernel)
theorem phi2144 : Nat.totient 2144 = 1056 := step (p := 2) (m := 1072) (by decide +kernel) (by decide) phi1072 (by decide +kernel)
theorem c2144 : Covered 2144 2145 := one (i := 2144) (by rw [phi2144]; decide)
theorem j2143x2145 : Covered 2143 2145 := join c2143 c2144
theorem j2142x2145 : Covered 2142 2145 := join c2142 j2143x2145
theorem phi143 : Nat.totient 143 = 120 := step (p := 11) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi715 : Nat.totient 715 = 480 := step (p := 5) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi2145 : Nat.totient 2145 = 960 := step (p := 3) (m := 715) (by decide +kernel) (by decide) phi715 (by decide +kernel)
theorem c2145 : Covered 2145 2146 := one (i := 2145) (by rw [phi2145]; decide)
theorem phi1073 : Nat.totient 1073 = 1008 := step (p := 29) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2146 : Nat.totient 2146 = 1008 := step (p := 2) (m := 1073) (by decide +kernel) (by decide) phi1073 (by decide +kernel)
theorem c2146 : Covered 2146 2147 := one (i := 2146) (by rw [phi2146]; decide)
theorem j2145x2147 : Covered 2145 2147 := join c2145 c2146
theorem phi113 : Nat.totient 113 = 112 := step (p := 113) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2147 : Nat.totient 2147 = 2016 := step (p := 19) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem c2147 : Covered 2147 2148 := one (i := 2147) (by rw [phi2147]; decide)
theorem phi179 : Nat.totient 179 = 178 := step (p := 179) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi537 : Nat.totient 537 = 356 := step (p := 3) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi1074 : Nat.totient 1074 = 356 := step (p := 2) (m := 537) (by decide +kernel) (by decide) phi537 (by decide +kernel)
theorem phi2148 : Nat.totient 2148 = 712 := step (p := 2) (m := 1074) (by decide +kernel) (by decide) phi1074 (by decide +kernel)
theorem c2148 : Covered 2148 2149 := one (i := 2148) (by rw [phi2148]; decide)
theorem j2147x2149 : Covered 2147 2149 := join c2147 c2148
theorem j2145x2149 : Covered 2145 2149 := join j2145x2147 j2147x2149
theorem j2142x2149 : Covered 2142 2149 := join j2142x2145 j2145x2149
theorem phi307 : Nat.totient 307 = 306 := step (p := 307) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2149 : Nat.totient 2149 = 1836 := step (p := 7) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem c2149 : Covered 2149 2150 := one (i := 2149) (by rw [phi2149]; decide)
theorem phi215 : Nat.totient 215 = 168 := step (p := 5) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1075 : Nat.totient 1075 = 840 := step (p := 5) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem phi2150 : Nat.totient 2150 = 840 := step (p := 2) (m := 1075) (by decide +kernel) (by decide) phi1075 (by decide +kernel)
theorem c2150 : Covered 2150 2151 := one (i := 2150) (by rw [phi2150]; decide)
theorem j2149x2151 : Covered 2149 2151 := join c2149 c2150
theorem phi239 : Nat.totient 239 = 238 := step (p := 239) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi717 : Nat.totient 717 = 476 := step (p := 3) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem phi2151 : Nat.totient 2151 = 1428 := step (p := 3) (m := 717) (by decide +kernel) (by decide) phi717 (by decide +kernel)

end GoldbachEnergy.LowerDenominators

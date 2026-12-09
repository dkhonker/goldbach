module

public import SideTail.LowerRatioPart00

@[expose] public section
namespace GoldbachEnergy.LowerDenominators
theorem c2151 : Covered 2151 2152 := one (i := 2151) (by rw [phi2151]; decide)
theorem phi269 : Nat.totient 269 = 268 := step (p := 269) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi538 : Nat.totient 538 = 268 := step (p := 2) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
theorem phi1076 : Nat.totient 1076 = 536 := step (p := 2) (m := 538) (by decide +kernel) (by decide) phi538 (by decide +kernel)
theorem phi2152 : Nat.totient 2152 = 1072 := step (p := 2) (m := 1076) (by decide +kernel) (by decide) phi1076 (by decide +kernel)
theorem c2152 : Covered 2152 2153 := one (i := 2152) (by rw [phi2152]; decide)
theorem j2151x2153 : Covered 2151 2153 := join c2151 c2152
theorem j2149x2153 : Covered 2149 2153 := join j2149x2151 j2151x2153
theorem phi2153 : Nat.totient 2153 = 2152 := step (p := 2153) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2153 : Covered 2153 2154 := one (i := 2153) (by rw [phi2153]; decide)
theorem phi359 : Nat.totient 359 = 358 := step (p := 359) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1077 : Nat.totient 1077 = 716 := step (p := 3) (m := 359) (by decide +kernel) (by decide) phi359 (by decide +kernel)
theorem phi2154 : Nat.totient 2154 = 716 := step (p := 2) (m := 1077) (by decide +kernel) (by decide) phi1077 (by decide +kernel)
theorem c2154 : Covered 2154 2155 := one (i := 2154) (by rw [phi2154]; decide)
theorem j2153x2155 : Covered 2153 2155 := join c2153 c2154
theorem phi431 : Nat.totient 431 = 430 := step (p := 431) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2155 : Nat.totient 2155 = 1720 := step (p := 5) (m := 431) (by decide +kernel) (by decide) phi431 (by decide +kernel)
theorem c2155 : Covered 2155 2156 := one (i := 2155) (by rw [phi2155]; decide)
theorem phi77 : Nat.totient 77 = 60 := step (p := 7) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi539 : Nat.totient 539 = 420 := step (p := 7) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi1078 : Nat.totient 1078 = 420 := step (p := 2) (m := 539) (by decide +kernel) (by decide) phi539 (by decide +kernel)
theorem phi2156 : Nat.totient 2156 = 840 := step (p := 2) (m := 1078) (by decide +kernel) (by decide) phi1078 (by decide +kernel)
theorem c2156 : Covered 2156 2157 := one (i := 2156) (by rw [phi2156]; decide)
theorem j2155x2157 : Covered 2155 2157 := join c2155 c2156
theorem j2153x2157 : Covered 2153 2157 := join j2153x2155 j2155x2157
theorem j2149x2157 : Covered 2149 2157 := join j2149x2153 j2153x2157
theorem j2142x2157 : Covered 2142 2157 := join j2142x2149 j2149x2157
theorem j2128x2157 : Covered 2128 2157 := join j2128x2142 j2142x2157
theorem j2100x2157 : Covered 2100 2157 := join j2100x2128 j2128x2157
theorem phi719 : Nat.totient 719 = 718 := step (p := 719) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2157 : Nat.totient 2157 = 1436 := step (p := 3) (m := 719) (by decide +kernel) (by decide) phi719 (by decide +kernel)
theorem c2157 : Covered 2157 2158 := one (i := 2157) (by rw [phi2157]; decide)
theorem phi83 : Nat.totient 83 = 82 := step (p := 83) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1079 : Nat.totient 1079 = 984 := step (p := 13) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi2158 : Nat.totient 2158 = 984 := step (p := 2) (m := 1079) (by decide +kernel) (by decide) phi1079 (by decide +kernel)
theorem c2158 : Covered 2158 2159 := one (i := 2158) (by rw [phi2158]; decide)
theorem phi127 : Nat.totient 127 = 126 := step (p := 127) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2159 : Nat.totient 2159 = 2016 := step (p := 17) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem c2159 : Covered 2159 2160 := one (i := 2159) (by rw [phi2159]; decide)
theorem j2158x2160 : Covered 2158 2160 := join c2158 c2159
theorem j2157x2160 : Covered 2157 2160 := join c2157 j2158x2160
theorem phi5 : Nat.totient 5 = 4 := step (p := 5) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi15 : Nat.totient 15 = 8 := step (p := 3) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi45 : Nat.totient 45 = 24 := step (p := 3) (m := 15) (by decide +kernel) (by decide) phi15 (by decide +kernel)
theorem phi135 : Nat.totient 135 = 72 := step (p := 3) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
theorem phi270 : Nat.totient 270 = 72 := step (p := 2) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem phi540 : Nat.totient 540 = 144 := step (p := 2) (m := 270) (by decide +kernel) (by decide) phi270 (by decide +kernel)
theorem phi1080 : Nat.totient 1080 = 288 := step (p := 2) (m := 540) (by decide +kernel) (by decide) phi540 (by decide +kernel)
theorem phi2160 : Nat.totient 2160 = 576 := step (p := 2) (m := 1080) (by decide +kernel) (by decide) phi1080 (by decide +kernel)
theorem c2160 : Covered 2160 2161 := one (i := 2160) (by rw [phi2160]; decide)
theorem phi2161 : Nat.totient 2161 = 2160 := step (p := 2161) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2161 : Covered 2161 2162 := one (i := 2161) (by rw [phi2161]; decide)
theorem j2160x2162 : Covered 2160 2162 := join c2160 c2161
theorem phi1081 : Nat.totient 1081 = 1012 := step (p := 23) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi2162 : Nat.totient 2162 = 1012 := step (p := 2) (m := 1081) (by decide +kernel) (by decide) phi1081 (by decide +kernel)
theorem c2162 : Covered 2162 2163 := one (i := 2162) (by rw [phi2162]; decide)
theorem phi103 : Nat.totient 103 = 102 := step (p := 103) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi721 : Nat.totient 721 = 612 := step (p := 7) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi2163 : Nat.totient 2163 = 1224 := step (p := 3) (m := 721) (by decide +kernel) (by decide) phi721 (by decide +kernel)
theorem c2163 : Covered 2163 2164 := one (i := 2163) (by rw [phi2163]; decide)
theorem j2162x2164 : Covered 2162 2164 := join c2162 c2163
theorem j2160x2164 : Covered 2160 2164 := join j2160x2162 j2162x2164
theorem j2157x2164 : Covered 2157 2164 := join j2157x2160 j2160x2164
theorem phi541 : Nat.totient 541 = 540 := step (p := 541) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1082 : Nat.totient 1082 = 540 := step (p := 2) (m := 541) (by decide +kernel) (by decide) phi541 (by decide +kernel)
theorem phi2164 : Nat.totient 2164 = 1080 := step (p := 2) (m := 1082) (by decide +kernel) (by decide) phi1082 (by decide +kernel)
theorem c2164 : Covered 2164 2165 := one (i := 2164) (by rw [phi2164]; decide)
theorem phi433 : Nat.totient 433 = 432 := step (p := 433) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2165 : Nat.totient 2165 = 1728 := step (p := 5) (m := 433) (by decide +kernel) (by decide) phi433 (by decide +kernel)
theorem c2165 : Covered 2165 2166 := one (i := 2165) (by rw [phi2165]; decide)
theorem phi361 : Nat.totient 361 = 342 := step (p := 19) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi1083 : Nat.totient 1083 = 684 := step (p := 3) (m := 361) (by decide +kernel) (by decide) phi361 (by decide +kernel)
theorem phi2166 : Nat.totient 2166 = 684 := step (p := 2) (m := 1083) (by decide +kernel) (by decide) phi1083 (by decide +kernel)
theorem c2166 : Covered 2166 2167 := one (i := 2166) (by rw [phi2166]; decide)
theorem j2165x2167 : Covered 2165 2167 := join c2165 c2166
theorem j2164x2167 : Covered 2164 2167 := join c2164 j2165x2167
theorem phi197 : Nat.totient 197 = 196 := step (p := 197) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2167 : Nat.totient 2167 = 1960 := step (p := 11) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem c2167 : Covered 2167 2168 := one (i := 2167) (by rw [phi2167]; decide)
theorem phi271 : Nat.totient 271 = 270 := step (p := 271) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi542 : Nat.totient 542 = 270 := step (p := 2) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem phi1084 : Nat.totient 1084 = 540 := step (p := 2) (m := 542) (by decide +kernel) (by decide) phi542 (by decide +kernel)
theorem phi2168 : Nat.totient 2168 = 1080 := step (p := 2) (m := 1084) (by decide +kernel) (by decide) phi1084 (by decide +kernel)
theorem c2168 : Covered 2168 2169 := one (i := 2168) (by rw [phi2168]; decide)
theorem j2167x2169 : Covered 2167 2169 := join c2167 c2168
theorem phi241 : Nat.totient 241 = 240 := step (p := 241) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi723 : Nat.totient 723 = 480 := step (p := 3) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem phi2169 : Nat.totient 2169 = 1440 := step (p := 3) (m := 723) (by decide +kernel) (by decide) phi723 (by decide +kernel)
theorem c2169 : Covered 2169 2170 := one (i := 2169) (by rw [phi2169]; decide)
theorem phi217 : Nat.totient 217 = 180 := step (p := 7) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1085 : Nat.totient 1085 = 720 := step (p := 5) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem phi2170 : Nat.totient 2170 = 720 := step (p := 2) (m := 1085) (by decide +kernel) (by decide) phi1085 (by decide +kernel)
theorem c2170 : Covered 2170 2171 := one (i := 2170) (by rw [phi2170]; decide)
theorem j2169x2171 : Covered 2169 2171 := join c2169 c2170
theorem j2167x2171 : Covered 2167 2171 := join j2167x2169 j2169x2171
theorem j2164x2171 : Covered 2164 2171 := join j2164x2167 j2167x2171
theorem j2157x2171 : Covered 2157 2171 := join j2157x2164 j2164x2171
theorem phi167 : Nat.totient 167 = 166 := step (p := 167) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2171 : Nat.totient 2171 = 1992 := step (p := 13) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem c2171 : Covered 2171 2172 := one (i := 2171) (by rw [phi2171]; decide)
theorem phi181 : Nat.totient 181 = 180 := step (p := 181) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi543 : Nat.totient 543 = 360 := step (p := 3) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi1086 : Nat.totient 1086 = 360 := step (p := 2) (m := 543) (by decide +kernel) (by decide) phi543 (by decide +kernel)
theorem phi2172 : Nat.totient 2172 = 720 := step (p := 2) (m := 1086) (by decide +kernel) (by decide) phi1086 (by decide +kernel)
theorem c2172 : Covered 2172 2173 := one (i := 2172) (by rw [phi2172]; decide)
theorem phi2173 : Nat.totient 2173 = 2080 := step (p := 41) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem c2173 : Covered 2173 2174 := one (i := 2173) (by rw [phi2173]; decide)
theorem j2172x2174 : Covered 2172 2174 := join c2172 c2173
theorem j2171x2174 : Covered 2171 2174 := join c2171 j2172x2174
theorem phi1087 : Nat.totient 1087 = 1086 := step (p := 1087) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2174 : Nat.totient 2174 = 1086 := step (p := 2) (m := 1087) (by decide +kernel) (by decide) phi1087 (by decide +kernel)
theorem c2174 : Covered 2174 2175 := one (i := 2174) (by rw [phi2174]; decide)
theorem phi29 : Nat.totient 29 = 28 := step (p := 29) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi145 : Nat.totient 145 = 112 := step (p := 5) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi725 : Nat.totient 725 = 560 := step (p := 5) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi2175 : Nat.totient 2175 = 1120 := step (p := 3) (m := 725) (by decide +kernel) (by decide) phi725 (by decide +kernel)
theorem c2175 : Covered 2175 2176 := one (i := 2175) (by rw [phi2175]; decide)
theorem j2174x2176 : Covered 2174 2176 := join c2174 c2175
theorem phi34 : Nat.totient 34 = 16 := step (p := 2) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi68 : Nat.totient 68 = 32 := step (p := 2) (m := 34) (by decide +kernel) (by decide) phi34 (by decide +kernel)
theorem phi136 : Nat.totient 136 = 64 := step (p := 2) (m := 68) (by decide +kernel) (by decide) phi68 (by decide +kernel)
theorem phi272 : Nat.totient 272 = 128 := step (p := 2) (m := 136) (by decide +kernel) (by decide) phi136 (by decide +kernel)
theorem phi544 : Nat.totient 544 = 256 := step (p := 2) (m := 272) (by decide +kernel) (by decide) phi272 (by decide +kernel)
theorem phi1088 : Nat.totient 1088 = 512 := step (p := 2) (m := 544) (by decide +kernel) (by decide) phi544 (by decide +kernel)
theorem phi2176 : Nat.totient 2176 = 1024 := step (p := 2) (m := 1088) (by decide +kernel) (by decide) phi1088 (by decide +kernel)
theorem c2176 : Covered 2176 2177 := one (i := 2176) (by rw [phi2176]; decide)
theorem phi311 : Nat.totient 311 = 310 := step (p := 311) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2177 : Nat.totient 2177 = 1860 := step (p := 7) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
theorem c2177 : Covered 2177 2178 := one (i := 2177) (by rw [phi2177]; decide)
theorem j2176x2178 : Covered 2176 2178 := join c2176 c2177
theorem j2174x2178 : Covered 2174 2178 := join j2174x2176 j2176x2178
theorem j2171x2178 : Covered 2171 2178 := join j2171x2174 j2174x2178
theorem phi121 : Nat.totient 121 = 110 := step (p := 11) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi363 : Nat.totient 363 = 220 := step (p := 3) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi1089 : Nat.totient 1089 = 660 := step (p := 3) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem phi2178 : Nat.totient 2178 = 660 := step (p := 2) (m := 1089) (by decide +kernel) (by decide) phi1089 (by decide +kernel)
theorem c2178 : Covered 2178 2179 := one (i := 2178) (by rw [phi2178]; decide)
theorem phi2179 : Nat.totient 2179 = 2178 := step (p := 2179) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2179 : Covered 2179 2180 := one (i := 2179) (by rw [phi2179]; decide)
theorem j2178x2180 : Covered 2178 2180 := join c2178 c2179
theorem phi109 : Nat.totient 109 = 108 := step (p := 109) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi545 : Nat.totient 545 = 432 := step (p := 5) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi1090 : Nat.totient 1090 = 432 := step (p := 2) (m := 545) (by decide +kernel) (by decide) phi545 (by decide +kernel)
theorem phi2180 : Nat.totient 2180 = 864 := step (p := 2) (m := 1090) (by decide +kernel) (by decide) phi1090 (by decide +kernel)
theorem c2180 : Covered 2180 2181 := one (i := 2180) (by rw [phi2180]; decide)
theorem phi727 : Nat.totient 727 = 726 := step (p := 727) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2181 : Nat.totient 2181 = 1452 := step (p := 3) (m := 727) (by decide +kernel) (by decide) phi727 (by decide +kernel)
theorem c2181 : Covered 2181 2182 := one (i := 2181) (by rw [phi2181]; decide)
theorem j2180x2182 : Covered 2180 2182 := join c2180 c2181
theorem j2178x2182 : Covered 2178 2182 := join j2178x2180 j2180x2182
theorem phi1091 : Nat.totient 1091 = 1090 := step (p := 1091) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2182 : Nat.totient 2182 = 1090 := step (p := 2) (m := 1091) (by decide +kernel) (by decide) phi1091 (by decide +kernel)
theorem c2182 : Covered 2182 2183 := one (i := 2182) (by rw [phi2182]; decide)
theorem phi2183 : Nat.totient 2183 = 2088 := step (p := 37) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem c2183 : Covered 2183 2184 := one (i := 2183) (by rw [phi2183]; decide)
theorem j2182x2184 : Covered 2182 2184 := join c2182 c2183
theorem phi91 : Nat.totient 91 = 72 := step (p := 7) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi273 : Nat.totient 273 = 144 := step (p := 3) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi546 : Nat.totient 546 = 144 := step (p := 2) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem phi1092 : Nat.totient 1092 = 288 := step (p := 2) (m := 546) (by decide +kernel) (by decide) phi546 (by decide +kernel)
theorem phi2184 : Nat.totient 2184 = 576 := step (p := 2) (m := 1092) (by decide +kernel) (by decide) phi1092 (by decide +kernel)
theorem c2184 : Covered 2184 2185 := one (i := 2184) (by rw [phi2184]; decide)
theorem phi437 : Nat.totient 437 = 396 := step (p := 19) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi2185 : Nat.totient 2185 = 1584 := step (p := 5) (m := 437) (by decide +kernel) (by decide) phi437 (by decide +kernel)
theorem c2185 : Covered 2185 2186 := one (i := 2185) (by rw [phi2185]; decide)
theorem j2184x2186 : Covered 2184 2186 := join c2184 c2185
theorem j2182x2186 : Covered 2182 2186 := join j2182x2184 j2184x2186
theorem j2178x2186 : Covered 2178 2186 := join j2178x2182 j2182x2186
theorem j2171x2186 : Covered 2171 2186 := join j2171x2178 j2178x2186
theorem j2157x2186 : Covered 2157 2186 := join j2157x2171 j2171x2186
theorem phi1093 : Nat.totient 1093 = 1092 := step (p := 1093) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2186 : Nat.totient 2186 = 1092 := step (p := 2) (m := 1093) (by decide +kernel) (by decide) phi1093 (by decide +kernel)
theorem c2186 : Covered 2186 2187 := one (i := 2186) (by rw [phi2186]; decide)
theorem phi3 : Nat.totient 3 = 2 := step (p := 3) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi9 : Nat.totient 9 = 6 := step (p := 3) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
theorem phi27 : Nat.totient 27 = 18 := step (p := 3) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem phi81 : Nat.totient 81 = 54 := step (p := 3) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
theorem phi243 : Nat.totient 243 = 162 := step (p := 3) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
theorem phi729 : Nat.totient 729 = 486 := step (p := 3) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem phi2187 : Nat.totient 2187 = 1458 := step (p := 3) (m := 729) (by decide +kernel) (by decide) phi729 (by decide +kernel)
theorem c2187 : Covered 2187 2188 := one (i := 2187) (by rw [phi2187]; decide)
theorem phi547 : Nat.totient 547 = 546 := step (p := 547) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1094 : Nat.totient 1094 = 546 := step (p := 2) (m := 547) (by decide +kernel) (by decide) phi547 (by decide +kernel)
theorem phi2188 : Nat.totient 2188 = 1092 := step (p := 2) (m := 1094) (by decide +kernel) (by decide) phi1094 (by decide +kernel)
theorem c2188 : Covered 2188 2189 := one (i := 2188) (by rw [phi2188]; decide)
theorem j2187x2189 : Covered 2187 2189 := join c2187 c2188
theorem j2186x2189 : Covered 2186 2189 := join c2186 j2187x2189
theorem phi199 : Nat.totient 199 = 198 := step (p := 199) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2189 : Nat.totient 2189 = 1980 := step (p := 11) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem c2189 : Covered 2189 2190 := one (i := 2189) (by rw [phi2189]; decide)
theorem phi365 : Nat.totient 365 = 288 := step (p := 5) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi1095 : Nat.totient 1095 = 576 := step (p := 3) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem phi2190 : Nat.totient 2190 = 576 := step (p := 2) (m := 1095) (by decide +kernel) (by decide) phi1095 (by decide +kernel)
theorem c2190 : Covered 2190 2191 := one (i := 2190) (by rw [phi2190]; decide)
theorem j2189x2191 : Covered 2189 2191 := join c2189 c2190
theorem phi313 : Nat.totient 313 = 312 := step (p := 313) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2191 : Nat.totient 2191 = 1872 := step (p := 7) (m := 313) (by decide +kernel) (by decide) phi313 (by decide +kernel)
theorem c2191 : Covered 2191 2192 := one (i := 2191) (by rw [phi2191]; decide)
theorem phi137 : Nat.totient 137 = 136 := step (p := 137) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi274 : Nat.totient 274 = 136 := step (p := 2) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi548 : Nat.totient 548 = 272 := step (p := 2) (m := 274) (by decide +kernel) (by decide) phi274 (by decide +kernel)
theorem phi1096 : Nat.totient 1096 = 544 := step (p := 2) (m := 548) (by decide +kernel) (by decide) phi548 (by decide +kernel)
theorem phi2192 : Nat.totient 2192 = 1088 := step (p := 2) (m := 1096) (by decide +kernel) (by decide) phi1096 (by decide +kernel)
theorem c2192 : Covered 2192 2193 := one (i := 2192) (by rw [phi2192]; decide)
theorem j2191x2193 : Covered 2191 2193 := join c2191 c2192
theorem j2189x2193 : Covered 2189 2193 := join j2189x2191 j2191x2193
theorem j2186x2193 : Covered 2186 2193 := join j2186x2189 j2189x2193
theorem phi731 : Nat.totient 731 = 672 := step (p := 17) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi2193 : Nat.totient 2193 = 1344 := step (p := 3) (m := 731) (by decide +kernel) (by decide) phi731 (by decide +kernel)
theorem c2193 : Covered 2193 2194 := one (i := 2193) (by rw [phi2193]; decide)
theorem phi1097 : Nat.totient 1097 = 1096 := step (p := 1097) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2194 : Nat.totient 2194 = 1096 := step (p := 2) (m := 1097) (by decide +kernel) (by decide) phi1097 (by decide +kernel)
theorem c2194 : Covered 2194 2195 := one (i := 2194) (by rw [phi2194]; decide)
theorem phi439 : Nat.totient 439 = 438 := step (p := 439) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2195 : Nat.totient 2195 = 1752 := step (p := 5) (m := 439) (by decide +kernel) (by decide) phi439 (by decide +kernel)
theorem c2195 : Covered 2195 2196 := one (i := 2195) (by rw [phi2195]; decide)
theorem j2194x2196 : Covered 2194 2196 := join c2194 c2195
theorem j2193x2196 : Covered 2193 2196 := join c2193 j2194x2196
theorem phi183 : Nat.totient 183 = 120 := step (p := 3) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi549 : Nat.totient 549 = 360 := step (p := 3) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem phi1098 : Nat.totient 1098 = 360 := step (p := 2) (m := 549) (by decide +kernel) (by decide) phi549 (by decide +kernel)
theorem phi2196 : Nat.totient 2196 = 720 := step (p := 2) (m := 1098) (by decide +kernel) (by decide) phi1098 (by decide +kernel)
theorem c2196 : Covered 2196 2197 := one (i := 2196) (by rw [phi2196]; decide)
theorem phi169 : Nat.totient 169 = 156 := step (p := 13) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi2197 : Nat.totient 2197 = 2028 := step (p := 13) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem c2197 : Covered 2197 2198 := one (i := 2197) (by rw [phi2197]; decide)
theorem j2196x2198 : Covered 2196 2198 := join c2196 c2197
theorem phi157 : Nat.totient 157 = 156 := step (p := 157) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1099 : Nat.totient 1099 = 936 := step (p := 7) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi2198 : Nat.totient 2198 = 936 := step (p := 2) (m := 1099) (by decide +kernel) (by decide) phi1099 (by decide +kernel)
theorem c2198 : Covered 2198 2199 := one (i := 2198) (by rw [phi2198]; decide)
theorem phi733 : Nat.totient 733 = 732 := step (p := 733) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2199 : Nat.totient 2199 = 1464 := step (p := 3) (m := 733) (by decide +kernel) (by decide) phi733 (by decide +kernel)
theorem c2199 : Covered 2199 2200 := one (i := 2199) (by rw [phi2199]; decide)
theorem j2198x2200 : Covered 2198 2200 := join c2198 c2199
theorem j2196x2200 : Covered 2196 2200 := join j2196x2198 j2198x2200
theorem j2193x2200 : Covered 2193 2200 := join j2193x2196 j2196x2200
theorem j2186x2200 : Covered 2186 2200 := join j2186x2193 j2193x2200
theorem phi55 : Nat.totient 55 = 40 := step (p := 5) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi275 : Nat.totient 275 = 200 := step (p := 5) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem phi550 : Nat.totient 550 = 200 := step (p := 2) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem phi1100 : Nat.totient 1100 = 400 := step (p := 2) (m := 550) (by decide +kernel) (by decide) phi550 (by decide +kernel)
theorem phi2200 : Nat.totient 2200 = 800 := step (p := 2) (m := 1100) (by decide +kernel) (by decide) phi1100 (by decide +kernel)
theorem c2200 : Covered 2200 2201 := one (i := 2200) (by rw [phi2200]; decide)
theorem phi2201 : Nat.totient 2201 = 2100 := step (p := 31) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem c2201 : Covered 2201 2202 := one (i := 2201) (by rw [phi2201]; decide)
theorem phi367 : Nat.totient 367 = 366 := step (p := 367) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1101 : Nat.totient 1101 = 732 := step (p := 3) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem phi2202 : Nat.totient 2202 = 732 := step (p := 2) (m := 1101) (by decide +kernel) (by decide) phi1101 (by decide +kernel)
theorem c2202 : Covered 2202 2203 := one (i := 2202) (by rw [phi2202]; decide)
theorem j2201x2203 : Covered 2201 2203 := join c2201 c2202
theorem j2200x2203 : Covered 2200 2203 := join c2200 j2201x2203
theorem phi2203 : Nat.totient 2203 = 2202 := step (p := 2203) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2203 : Covered 2203 2204 := one (i := 2203) (by rw [phi2203]; decide)
theorem phi551 : Nat.totient 551 = 504 := step (p := 19) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi1102 : Nat.totient 1102 = 504 := step (p := 2) (m := 551) (by decide +kernel) (by decide) phi551 (by decide +kernel)
theorem phi2204 : Nat.totient 2204 = 1008 := step (p := 2) (m := 1102) (by decide +kernel) (by decide) phi1102 (by decide +kernel)
theorem c2204 : Covered 2204 2205 := one (i := 2204) (by rw [phi2204]; decide)
theorem j2203x2205 : Covered 2203 2205 := join c2203 c2204
theorem phi49 : Nat.totient 49 = 42 := step (p := 7) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi245 : Nat.totient 245 = 168 := step (p := 5) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi735 : Nat.totient 735 = 336 := step (p := 3) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem phi2205 : Nat.totient 2205 = 1008 := step (p := 3) (m := 735) (by decide +kernel) (by decide) phi735 (by decide +kernel)
theorem c2205 : Covered 2205 2206 := one (i := 2205) (by rw [phi2205]; decide)
theorem phi1103 : Nat.totient 1103 = 1102 := step (p := 1103) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2206 : Nat.totient 2206 = 1102 := step (p := 2) (m := 1103) (by decide +kernel) (by decide) phi1103 (by decide +kernel)
theorem c2206 : Covered 2206 2207 := one (i := 2206) (by rw [phi2206]; decide)
theorem j2205x2207 : Covered 2205 2207 := join c2205 c2206
theorem j2203x2207 : Covered 2203 2207 := join j2203x2205 j2205x2207

end GoldbachEnergy.LowerDenominators

module

public import SideTail.LowerRatioPart01

@[expose] public section
namespace GoldbachEnergy.LowerDenominators
theorem j2200x2207 : Covered 2200 2207 := join j2200x2203 j2203x2207
theorem phi2207 : Nat.totient 2207 = 2206 := step (p := 2207) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2207 : Covered 2207 2208 := one (i := 2207) (by rw [phi2207]; decide)
theorem phi69 : Nat.totient 69 = 44 := step (p := 3) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi138 : Nat.totient 138 = 44 := step (p := 2) (m := 69) (by decide +kernel) (by decide) phi69 (by decide +kernel)
theorem phi276 : Nat.totient 276 = 88 := step (p := 2) (m := 138) (by decide +kernel) (by decide) phi138 (by decide +kernel)
theorem phi552 : Nat.totient 552 = 176 := step (p := 2) (m := 276) (by decide +kernel) (by decide) phi276 (by decide +kernel)
theorem phi1104 : Nat.totient 1104 = 352 := step (p := 2) (m := 552) (by decide +kernel) (by decide) phi552 (by decide +kernel)
theorem phi2208 : Nat.totient 2208 = 704 := step (p := 2) (m := 1104) (by decide +kernel) (by decide) phi1104 (by decide +kernel)
theorem c2208 : Covered 2208 2209 := one (i := 2208) (by rw [phi2208]; decide)
theorem j2207x2209 : Covered 2207 2209 := join c2207 c2208
theorem phi2209 : Nat.totient 2209 = 2162 := step (p := 47) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem c2209 : Covered 2209 2210 := one (i := 2209) (by rw [phi2209]; decide)
theorem phi221 : Nat.totient 221 = 192 := step (p := 13) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi1105 : Nat.totient 1105 = 768 := step (p := 5) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem phi2210 : Nat.totient 2210 = 768 := step (p := 2) (m := 1105) (by decide +kernel) (by decide) phi1105 (by decide +kernel)
theorem c2210 : Covered 2210 2211 := one (i := 2210) (by rw [phi2210]; decide)
theorem j2209x2211 : Covered 2209 2211 := join c2209 c2210
theorem j2207x2211 : Covered 2207 2211 := join j2207x2209 j2209x2211
theorem phi737 : Nat.totient 737 = 660 := step (p := 11) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi2211 : Nat.totient 2211 = 1320 := step (p := 3) (m := 737) (by decide +kernel) (by decide) phi737 (by decide +kernel)
theorem c2211 : Covered 2211 2212 := one (i := 2211) (by rw [phi2211]; decide)
theorem phi553 : Nat.totient 553 = 468 := step (p := 7) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi1106 : Nat.totient 1106 = 468 := step (p := 2) (m := 553) (by decide +kernel) (by decide) phi553 (by decide +kernel)
theorem phi2212 : Nat.totient 2212 = 936 := step (p := 2) (m := 1106) (by decide +kernel) (by decide) phi1106 (by decide +kernel)
theorem c2212 : Covered 2212 2213 := one (i := 2212) (by rw [phi2212]; decide)
theorem j2211x2213 : Covered 2211 2213 := join c2211 c2212
theorem phi2213 : Nat.totient 2213 = 2212 := step (p := 2213) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2213 : Covered 2213 2214 := one (i := 2213) (by rw [phi2213]; decide)
theorem phi123 : Nat.totient 123 = 80 := step (p := 3) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi369 : Nat.totient 369 = 240 := step (p := 3) (m := 123) (by decide +kernel) (by decide) phi123 (by decide +kernel)
theorem phi1107 : Nat.totient 1107 = 720 := step (p := 3) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem phi2214 : Nat.totient 2214 = 720 := step (p := 2) (m := 1107) (by decide +kernel) (by decide) phi1107 (by decide +kernel)
theorem c2214 : Covered 2214 2215 := one (i := 2214) (by rw [phi2214]; decide)
theorem j2213x2215 : Covered 2213 2215 := join c2213 c2214
theorem j2211x2215 : Covered 2211 2215 := join j2211x2213 j2213x2215
theorem j2207x2215 : Covered 2207 2215 := join j2207x2211 j2211x2215
theorem j2200x2215 : Covered 2200 2215 := join j2200x2207 j2207x2215
theorem j2186x2215 : Covered 2186 2215 := join j2186x2200 j2200x2215
theorem j2157x2215 : Covered 2157 2215 := join j2157x2186 j2186x2215
theorem j2100x2215 : Covered 2100 2215 := join j2100x2157 j2157x2215
theorem phi443 : Nat.totient 443 = 442 := step (p := 443) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2215 : Nat.totient 2215 = 1768 := step (p := 5) (m := 443) (by decide +kernel) (by decide) phi443 (by decide +kernel)
theorem c2215 : Covered 2215 2216 := one (i := 2215) (by rw [phi2215]; decide)
theorem phi277 : Nat.totient 277 = 276 := step (p := 277) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi554 : Nat.totient 554 = 276 := step (p := 2) (m := 277) (by decide +kernel) (by decide) phi277 (by decide +kernel)
theorem phi1108 : Nat.totient 1108 = 552 := step (p := 2) (m := 554) (by decide +kernel) (by decide) phi554 (by decide +kernel)
theorem phi2216 : Nat.totient 2216 = 1104 := step (p := 2) (m := 1108) (by decide +kernel) (by decide) phi1108 (by decide +kernel)
theorem c2216 : Covered 2216 2217 := one (i := 2216) (by rw [phi2216]; decide)
theorem phi739 : Nat.totient 739 = 738 := step (p := 739) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2217 : Nat.totient 2217 = 1476 := step (p := 3) (m := 739) (by decide +kernel) (by decide) phi739 (by decide +kernel)
theorem c2217 : Covered 2217 2218 := one (i := 2217) (by rw [phi2217]; decide)
theorem j2216x2218 : Covered 2216 2218 := join c2216 c2217
theorem j2215x2218 : Covered 2215 2218 := join c2215 j2216x2218
theorem phi1109 : Nat.totient 1109 = 1108 := step (p := 1109) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2218 : Nat.totient 2218 = 1108 := step (p := 2) (m := 1109) (by decide +kernel) (by decide) phi1109 (by decide +kernel)
theorem c2218 : Covered 2218 2219 := one (i := 2218) (by rw [phi2218]; decide)
theorem phi317 : Nat.totient 317 = 316 := step (p := 317) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2219 : Nat.totient 2219 = 1896 := step (p := 7) (m := 317) (by decide +kernel) (by decide) phi317 (by decide +kernel)
theorem c2219 : Covered 2219 2220 := one (i := 2219) (by rw [phi2219]; decide)
theorem j2218x2220 : Covered 2218 2220 := join c2218 c2219
theorem phi185 : Nat.totient 185 = 144 := step (p := 5) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi555 : Nat.totient 555 = 288 := step (p := 3) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi1110 : Nat.totient 1110 = 288 := step (p := 2) (m := 555) (by decide +kernel) (by decide) phi555 (by decide +kernel)
theorem phi2220 : Nat.totient 2220 = 576 := step (p := 2) (m := 1110) (by decide +kernel) (by decide) phi1110 (by decide +kernel)
theorem c2220 : Covered 2220 2221 := one (i := 2220) (by rw [phi2220]; decide)
theorem phi2221 : Nat.totient 2221 = 2220 := step (p := 2221) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2221 : Covered 2221 2222 := one (i := 2221) (by rw [phi2221]; decide)
theorem j2220x2222 : Covered 2220 2222 := join c2220 c2221
theorem j2218x2222 : Covered 2218 2222 := join j2218x2220 j2220x2222
theorem j2215x2222 : Covered 2215 2222 := join j2215x2218 j2218x2222
theorem phi1111 : Nat.totient 1111 = 1000 := step (p := 11) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi2222 : Nat.totient 2222 = 1000 := step (p := 2) (m := 1111) (by decide +kernel) (by decide) phi1111 (by decide +kernel)
theorem c2222 : Covered 2222 2223 := one (i := 2222) (by rw [phi2222]; decide)
theorem phi247 : Nat.totient 247 = 216 := step (p := 13) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi741 : Nat.totient 741 = 432 := step (p := 3) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem phi2223 : Nat.totient 2223 = 1296 := step (p := 3) (m := 741) (by decide +kernel) (by decide) phi741 (by decide +kernel)
theorem c2223 : Covered 2223 2224 := one (i := 2223) (by rw [phi2223]; decide)
theorem phi139 : Nat.totient 139 = 138 := step (p := 139) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi278 : Nat.totient 278 = 138 := step (p := 2) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi556 : Nat.totient 556 = 276 := step (p := 2) (m := 278) (by decide +kernel) (by decide) phi278 (by decide +kernel)
theorem phi1112 : Nat.totient 1112 = 552 := step (p := 2) (m := 556) (by decide +kernel) (by decide) phi556 (by decide +kernel)
theorem phi2224 : Nat.totient 2224 = 1104 := step (p := 2) (m := 1112) (by decide +kernel) (by decide) phi1112 (by decide +kernel)
theorem c2224 : Covered 2224 2225 := one (i := 2224) (by rw [phi2224]; decide)
theorem j2223x2225 : Covered 2223 2225 := join c2223 c2224
theorem j2222x2225 : Covered 2222 2225 := join c2222 j2223x2225
theorem phi445 : Nat.totient 445 = 352 := step (p := 5) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi2225 : Nat.totient 2225 = 1760 := step (p := 5) (m := 445) (by decide +kernel) (by decide) phi445 (by decide +kernel)
theorem c2225 : Covered 2225 2226 := one (i := 2225) (by rw [phi2225]; decide)
theorem phi371 : Nat.totient 371 = 312 := step (p := 7) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi1113 : Nat.totient 1113 = 624 := step (p := 3) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem phi2226 : Nat.totient 2226 = 624 := step (p := 2) (m := 1113) (by decide +kernel) (by decide) phi1113 (by decide +kernel)
theorem c2226 : Covered 2226 2227 := one (i := 2226) (by rw [phi2226]; decide)
theorem j2225x2227 : Covered 2225 2227 := join c2225 c2226
theorem phi131 : Nat.totient 131 = 130 := step (p := 131) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2227 : Nat.totient 2227 = 2080 := step (p := 17) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem c2227 : Covered 2227 2228 := one (i := 2227) (by rw [phi2227]; decide)
theorem phi557 : Nat.totient 557 = 556 := step (p := 557) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1114 : Nat.totient 1114 = 556 := step (p := 2) (m := 557) (by decide +kernel) (by decide) phi557 (by decide +kernel)
theorem phi2228 : Nat.totient 2228 = 1112 := step (p := 2) (m := 1114) (by decide +kernel) (by decide) phi1114 (by decide +kernel)
theorem c2228 : Covered 2228 2229 := one (i := 2228) (by rw [phi2228]; decide)
theorem j2227x2229 : Covered 2227 2229 := join c2227 c2228
theorem j2225x2229 : Covered 2225 2229 := join j2225x2227 j2227x2229
theorem j2222x2229 : Covered 2222 2229 := join j2222x2225 j2225x2229
theorem j2215x2229 : Covered 2215 2229 := join j2215x2222 j2222x2229
theorem phi743 : Nat.totient 743 = 742 := step (p := 743) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2229 : Nat.totient 2229 = 1484 := step (p := 3) (m := 743) (by decide +kernel) (by decide) phi743 (by decide +kernel)
theorem c2229 : Covered 2229 2230 := one (i := 2229) (by rw [phi2229]; decide)
theorem phi223 : Nat.totient 223 = 222 := step (p := 223) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1115 : Nat.totient 1115 = 888 := step (p := 5) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi2230 : Nat.totient 2230 = 888 := step (p := 2) (m := 1115) (by decide +kernel) (by decide) phi1115 (by decide +kernel)
theorem c2230 : Covered 2230 2231 := one (i := 2230) (by rw [phi2230]; decide)
theorem phi2231 : Nat.totient 2231 = 2112 := step (p := 23) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem c2231 : Covered 2231 2232 := one (i := 2231) (by rw [phi2231]; decide)
theorem j2230x2232 : Covered 2230 2232 := join c2230 c2231
theorem j2229x2232 : Covered 2229 2232 := join c2229 j2230x2232
theorem phi93 : Nat.totient 93 = 60 := step (p := 3) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi279 : Nat.totient 279 = 180 := step (p := 3) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem phi558 : Nat.totient 558 = 180 := step (p := 2) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
theorem phi1116 : Nat.totient 1116 = 360 := step (p := 2) (m := 558) (by decide +kernel) (by decide) phi558 (by decide +kernel)
theorem phi2232 : Nat.totient 2232 = 720 := step (p := 2) (m := 1116) (by decide +kernel) (by decide) phi1116 (by decide +kernel)
theorem c2232 : Covered 2232 2233 := one (i := 2232) (by rw [phi2232]; decide)
theorem phi319 : Nat.totient 319 = 280 := step (p := 11) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi2233 : Nat.totient 2233 = 1680 := step (p := 7) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
theorem c2233 : Covered 2233 2234 := one (i := 2233) (by rw [phi2233]; decide)
theorem j2232x2234 : Covered 2232 2234 := join c2232 c2233
theorem phi1117 : Nat.totient 1117 = 1116 := step (p := 1117) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2234 : Nat.totient 2234 = 1116 := step (p := 2) (m := 1117) (by decide +kernel) (by decide) phi1117 (by decide +kernel)
theorem c2234 : Covered 2234 2235 := one (i := 2234) (by rw [phi2234]; decide)
theorem phi149 : Nat.totient 149 = 148 := step (p := 149) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi745 : Nat.totient 745 = 592 := step (p := 5) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi2235 : Nat.totient 2235 = 1184 := step (p := 3) (m := 745) (by decide +kernel) (by decide) phi745 (by decide +kernel)
theorem c2235 : Covered 2235 2236 := one (i := 2235) (by rw [phi2235]; decide)
theorem j2234x2236 : Covered 2234 2236 := join c2234 c2235
theorem j2232x2236 : Covered 2232 2236 := join j2232x2234 j2234x2236
theorem j2229x2236 : Covered 2229 2236 := join j2229x2232 j2232x2236
theorem phi559 : Nat.totient 559 = 504 := step (p := 13) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1118 : Nat.totient 1118 = 504 := step (p := 2) (m := 559) (by decide +kernel) (by decide) phi559 (by decide +kernel)
theorem phi2236 : Nat.totient 2236 = 1008 := step (p := 2) (m := 1118) (by decide +kernel) (by decide) phi1118 (by decide +kernel)
theorem c2236 : Covered 2236 2237 := one (i := 2236) (by rw [phi2236]; decide)
theorem phi2237 : Nat.totient 2237 = 2236 := step (p := 2237) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2237 : Covered 2237 2238 := one (i := 2237) (by rw [phi2237]; decide)
theorem j2236x2238 : Covered 2236 2238 := join c2236 c2237
theorem phi373 : Nat.totient 373 = 372 := step (p := 373) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1119 : Nat.totient 1119 = 744 := step (p := 3) (m := 373) (by decide +kernel) (by decide) phi373 (by decide +kernel)
theorem phi2238 : Nat.totient 2238 = 744 := step (p := 2) (m := 1119) (by decide +kernel) (by decide) phi1119 (by decide +kernel)
theorem c2238 : Covered 2238 2239 := one (i := 2238) (by rw [phi2238]; decide)
theorem phi2239 : Nat.totient 2239 = 2238 := step (p := 2239) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2239 : Covered 2239 2240 := one (i := 2239) (by rw [phi2239]; decide)
theorem j2238x2240 : Covered 2238 2240 := join c2238 c2239
theorem j2236x2240 : Covered 2236 2240 := join j2236x2238 j2238x2240
theorem phi70 : Nat.totient 70 = 24 := step (p := 2) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi140 : Nat.totient 140 = 48 := step (p := 2) (m := 70) (by decide +kernel) (by decide) phi70 (by decide +kernel)
theorem phi280 : Nat.totient 280 = 96 := step (p := 2) (m := 140) (by decide +kernel) (by decide) phi140 (by decide +kernel)
theorem phi560 : Nat.totient 560 = 192 := step (p := 2) (m := 280) (by decide +kernel) (by decide) phi280 (by decide +kernel)
theorem phi1120 : Nat.totient 1120 = 384 := step (p := 2) (m := 560) (by decide +kernel) (by decide) phi560 (by decide +kernel)
theorem phi2240 : Nat.totient 2240 = 768 := step (p := 2) (m := 1120) (by decide +kernel) (by decide) phi1120 (by decide +kernel)
theorem c2240 : Covered 2240 2241 := one (i := 2240) (by rw [phi2240]; decide)
theorem phi249 : Nat.totient 249 = 164 := step (p := 3) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi747 : Nat.totient 747 = 492 := step (p := 3) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem phi2241 : Nat.totient 2241 = 1476 := step (p := 3) (m := 747) (by decide +kernel) (by decide) phi747 (by decide +kernel)
theorem c2241 : Covered 2241 2242 := one (i := 2241) (by rw [phi2241]; decide)
theorem j2240x2242 : Covered 2240 2242 := join c2240 c2241
theorem phi1121 : Nat.totient 1121 = 1044 := step (p := 19) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2242 : Nat.totient 2242 = 1044 := step (p := 2) (m := 1121) (by decide +kernel) (by decide) phi1121 (by decide +kernel)
theorem c2242 : Covered 2242 2243 := one (i := 2242) (by rw [phi2242]; decide)
theorem phi2243 : Nat.totient 2243 = 2242 := step (p := 2243) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2243 : Covered 2243 2244 := one (i := 2243) (by rw [phi2243]; decide)
theorem j2242x2244 : Covered 2242 2244 := join c2242 c2243
theorem j2240x2244 : Covered 2240 2244 := join j2240x2242 j2242x2244
theorem j2236x2244 : Covered 2236 2244 := join j2236x2240 j2240x2244
theorem j2229x2244 : Covered 2229 2244 := join j2229x2236 j2236x2244
theorem j2215x2244 : Covered 2215 2244 := join j2215x2229 j2229x2244
theorem phi187 : Nat.totient 187 = 160 := step (p := 11) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi561 : Nat.totient 561 = 320 := step (p := 3) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem phi1122 : Nat.totient 1122 = 320 := step (p := 2) (m := 561) (by decide +kernel) (by decide) phi561 (by decide +kernel)
theorem phi2244 : Nat.totient 2244 = 640 := step (p := 2) (m := 1122) (by decide +kernel) (by decide) phi1122 (by decide +kernel)
theorem c2244 : Covered 2244 2245 := one (i := 2244) (by rw [phi2244]; decide)
theorem phi449 : Nat.totient 449 = 448 := step (p := 449) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2245 : Nat.totient 2245 = 1792 := step (p := 5) (m := 449) (by decide +kernel) (by decide) phi449 (by decide +kernel)
theorem c2245 : Covered 2245 2246 := one (i := 2245) (by rw [phi2245]; decide)
theorem phi1123 : Nat.totient 1123 = 1122 := step (p := 1123) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2246 : Nat.totient 2246 = 1122 := step (p := 2) (m := 1123) (by decide +kernel) (by decide) phi1123 (by decide +kernel)
theorem c2246 : Covered 2246 2247 := one (i := 2246) (by rw [phi2246]; decide)
theorem j2245x2247 : Covered 2245 2247 := join c2245 c2246
theorem j2244x2247 : Covered 2244 2247 := join c2244 j2245x2247
theorem phi749 : Nat.totient 749 = 636 := step (p := 7) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi2247 : Nat.totient 2247 = 1272 := step (p := 3) (m := 749) (by decide +kernel) (by decide) phi749 (by decide +kernel)
theorem c2247 : Covered 2247 2248 := one (i := 2247) (by rw [phi2247]; decide)
theorem phi281 : Nat.totient 281 = 280 := step (p := 281) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi562 : Nat.totient 562 = 280 := step (p := 2) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
theorem phi1124 : Nat.totient 1124 = 560 := step (p := 2) (m := 562) (by decide +kernel) (by decide) phi562 (by decide +kernel)
theorem phi2248 : Nat.totient 2248 = 1120 := step (p := 2) (m := 1124) (by decide +kernel) (by decide) phi1124 (by decide +kernel)
theorem c2248 : Covered 2248 2249 := one (i := 2248) (by rw [phi2248]; decide)
theorem j2247x2249 : Covered 2247 2249 := join c2247 c2248
theorem phi173 : Nat.totient 173 = 172 := step (p := 173) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2249 : Nat.totient 2249 = 2064 := step (p := 13) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem c2249 : Covered 2249 2250 := one (i := 2249) (by rw [phi2249]; decide)
theorem phi25 : Nat.totient 25 = 20 := step (p := 5) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi125 : Nat.totient 125 = 100 := step (p := 5) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi375 : Nat.totient 375 = 200 := step (p := 3) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem phi1125 : Nat.totient 1125 = 600 := step (p := 3) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem phi2250 : Nat.totient 2250 = 600 := step (p := 2) (m := 1125) (by decide +kernel) (by decide) phi1125 (by decide +kernel)
theorem c2250 : Covered 2250 2251 := one (i := 2250) (by rw [phi2250]; decide)
theorem j2249x2251 : Covered 2249 2251 := join c2249 c2250
theorem j2247x2251 : Covered 2247 2251 := join j2247x2249 j2249x2251
theorem j2244x2251 : Covered 2244 2251 := join j2244x2247 j2247x2251
theorem phi2251 : Nat.totient 2251 = 2250 := step (p := 2251) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2251 : Covered 2251 2252 := one (i := 2251) (by rw [phi2251]; decide)
theorem phi563 : Nat.totient 563 = 562 := step (p := 563) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1126 : Nat.totient 1126 = 562 := step (p := 2) (m := 563) (by decide +kernel) (by decide) phi563 (by decide +kernel)
theorem phi2252 : Nat.totient 2252 = 1124 := step (p := 2) (m := 1126) (by decide +kernel) (by decide) phi1126 (by decide +kernel)
theorem c2252 : Covered 2252 2253 := one (i := 2252) (by rw [phi2252]; decide)
theorem phi751 : Nat.totient 751 = 750 := step (p := 751) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2253 : Nat.totient 2253 = 1500 := step (p := 3) (m := 751) (by decide +kernel) (by decide) phi751 (by decide +kernel)
theorem c2253 : Covered 2253 2254 := one (i := 2253) (by rw [phi2253]; decide)
theorem j2252x2254 : Covered 2252 2254 := join c2252 c2253
theorem j2251x2254 : Covered 2251 2254 := join c2251 j2252x2254
theorem phi161 : Nat.totient 161 = 132 := step (p := 7) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi1127 : Nat.totient 1127 = 924 := step (p := 7) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi2254 : Nat.totient 2254 = 924 := step (p := 2) (m := 1127) (by decide +kernel) (by decide) phi1127 (by decide +kernel)
theorem c2254 : Covered 2254 2255 := one (i := 2254) (by rw [phi2254]; decide)
theorem phi451 : Nat.totient 451 = 400 := step (p := 11) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi2255 : Nat.totient 2255 = 1600 := step (p := 5) (m := 451) (by decide +kernel) (by decide) phi451 (by decide +kernel)
theorem c2255 : Covered 2255 2256 := one (i := 2255) (by rw [phi2255]; decide)
theorem j2254x2256 : Covered 2254 2256 := join c2254 c2255
theorem phi141 : Nat.totient 141 = 92 := step (p := 3) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi282 : Nat.totient 282 = 92 := step (p := 2) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
theorem phi564 : Nat.totient 564 = 184 := step (p := 2) (m := 282) (by decide +kernel) (by decide) phi282 (by decide +kernel)
theorem phi1128 : Nat.totient 1128 = 368 := step (p := 2) (m := 564) (by decide +kernel) (by decide) phi564 (by decide +kernel)
theorem phi2256 : Nat.totient 2256 = 736 := step (p := 2) (m := 1128) (by decide +kernel) (by decide) phi1128 (by decide +kernel)
theorem c2256 : Covered 2256 2257 := one (i := 2256) (by rw [phi2256]; decide)
theorem phi2257 : Nat.totient 2257 = 2160 := step (p := 37) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem c2257 : Covered 2257 2258 := one (i := 2257) (by rw [phi2257]; decide)
theorem j2256x2258 : Covered 2256 2258 := join c2256 c2257
theorem j2254x2258 : Covered 2254 2258 := join j2254x2256 j2256x2258
theorem j2251x2258 : Covered 2251 2258 := join j2251x2254 j2254x2258
theorem j2244x2258 : Covered 2244 2258 := join j2244x2251 j2251x2258
theorem phi1129 : Nat.totient 1129 = 1128 := step (p := 1129) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2258 : Nat.totient 2258 = 1128 := step (p := 2) (m := 1129) (by decide +kernel) (by decide) phi1129 (by decide +kernel)
theorem c2258 : Covered 2258 2259 := one (i := 2258) (by rw [phi2258]; decide)
theorem phi251 : Nat.totient 251 = 250 := step (p := 251) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi753 : Nat.totient 753 = 500 := step (p := 3) (m := 251) (by decide +kernel) (by decide) phi251 (by decide +kernel)
theorem phi2259 : Nat.totient 2259 = 1500 := step (p := 3) (m := 753) (by decide +kernel) (by decide) phi753 (by decide +kernel)
theorem c2259 : Covered 2259 2260 := one (i := 2259) (by rw [phi2259]; decide)
theorem phi565 : Nat.totient 565 = 448 := step (p := 5) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi1130 : Nat.totient 1130 = 448 := step (p := 2) (m := 565) (by decide +kernel) (by decide) phi565 (by decide +kernel)
theorem phi2260 : Nat.totient 2260 = 896 := step (p := 2) (m := 1130) (by decide +kernel) (by decide) phi1130 (by decide +kernel)
theorem c2260 : Covered 2260 2261 := one (i := 2260) (by rw [phi2260]; decide)
theorem j2259x2261 : Covered 2259 2261 := join c2259 c2260
theorem j2258x2261 : Covered 2258 2261 := join c2258 j2259x2261
theorem phi323 : Nat.totient 323 = 288 := step (p := 17) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi2261 : Nat.totient 2261 = 1728 := step (p := 7) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
theorem c2261 : Covered 2261 2262 := one (i := 2261) (by rw [phi2261]; decide)
theorem phi377 : Nat.totient 377 = 336 := step (p := 13) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi1131 : Nat.totient 1131 = 672 := step (p := 3) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem phi2262 : Nat.totient 2262 = 672 := step (p := 2) (m := 1131) (by decide +kernel) (by decide) phi1131 (by decide +kernel)
theorem c2262 : Covered 2262 2263 := one (i := 2262) (by rw [phi2262]; decide)
theorem j2261x2263 : Covered 2261 2263 := join c2261 c2262
theorem phi2263 : Nat.totient 2263 = 2160 := step (p := 31) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem c2263 : Covered 2263 2264 := one (i := 2263) (by rw [phi2263]; decide)
theorem phi283 : Nat.totient 283 = 282 := step (p := 283) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi566 : Nat.totient 566 = 282 := step (p := 2) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem phi1132 : Nat.totient 1132 = 564 := step (p := 2) (m := 566) (by decide +kernel) (by decide) phi566 (by decide +kernel)
theorem phi2264 : Nat.totient 2264 = 1128 := step (p := 2) (m := 1132) (by decide +kernel) (by decide) phi1132 (by decide +kernel)
theorem c2264 : Covered 2264 2265 := one (i := 2264) (by rw [phi2264]; decide)
theorem j2263x2265 : Covered 2263 2265 := join c2263 c2264
theorem j2261x2265 : Covered 2261 2265 := join j2261x2263 j2263x2265
theorem j2258x2265 : Covered 2258 2265 := join j2258x2261 j2261x2265
theorem phi755 : Nat.totient 755 = 600 := step (p := 5) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi2265 : Nat.totient 2265 = 1200 := step (p := 3) (m := 755) (by decide +kernel) (by decide) phi755 (by decide +kernel)

end GoldbachEnergy.LowerDenominators

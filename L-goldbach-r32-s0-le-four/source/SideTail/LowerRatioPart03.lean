module

public import SideTail.LowerRatioPart02

@[expose] public section
namespace GoldbachEnergy.LowerDenominators
theorem c2265 : Covered 2265 2266 := one (i := 2265) (by rw [phi2265]; decide)
theorem phi1133 : Nat.totient 1133 = 1020 := step (p := 11) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi2266 : Nat.totient 2266 = 1020 := step (p := 2) (m := 1133) (by decide +kernel) (by decide) phi1133 (by decide +kernel)
theorem c2266 : Covered 2266 2267 := one (i := 2266) (by rw [phi2266]; decide)
theorem j2265x2267 : Covered 2265 2267 := join c2265 c2266
theorem phi2267 : Nat.totient 2267 = 2266 := step (p := 2267) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2267 : Covered 2267 2268 := one (i := 2267) (by rw [phi2267]; decide)
theorem phi21 : Nat.totient 21 = 12 := step (p := 3) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi63 : Nat.totient 63 = 36 := step (p := 3) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem phi189 : Nat.totient 189 = 108 := step (p := 3) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem phi567 : Nat.totient 567 = 324 := step (p := 3) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem phi1134 : Nat.totient 1134 = 324 := step (p := 2) (m := 567) (by decide +kernel) (by decide) phi567 (by decide +kernel)
theorem phi2268 : Nat.totient 2268 = 648 := step (p := 2) (m := 1134) (by decide +kernel) (by decide) phi1134 (by decide +kernel)
theorem c2268 : Covered 2268 2269 := one (i := 2268) (by rw [phi2268]; decide)
theorem j2267x2269 : Covered 2267 2269 := join c2267 c2268
theorem j2265x2269 : Covered 2265 2269 := join j2265x2267 j2267x2269
theorem phi2269 : Nat.totient 2269 = 2268 := step (p := 2269) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2269 : Covered 2269 2270 := one (i := 2269) (by rw [phi2269]; decide)
theorem phi227 : Nat.totient 227 = 226 := step (p := 227) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1135 : Nat.totient 1135 = 904 := step (p := 5) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem phi2270 : Nat.totient 2270 = 904 := step (p := 2) (m := 1135) (by decide +kernel) (by decide) phi1135 (by decide +kernel)
theorem c2270 : Covered 2270 2271 := one (i := 2270) (by rw [phi2270]; decide)
theorem j2269x2271 : Covered 2269 2271 := join c2269 c2270
theorem phi757 : Nat.totient 757 = 756 := step (p := 757) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2271 : Nat.totient 2271 = 1512 := step (p := 3) (m := 757) (by decide +kernel) (by decide) phi757 (by decide +kernel)
theorem c2271 : Covered 2271 2272 := one (i := 2271) (by rw [phi2271]; decide)
theorem phi142 : Nat.totient 142 = 70 := step (p := 2) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi284 : Nat.totient 284 = 140 := step (p := 2) (m := 142) (by decide +kernel) (by decide) phi142 (by decide +kernel)
theorem phi568 : Nat.totient 568 = 280 := step (p := 2) (m := 284) (by decide +kernel) (by decide) phi284 (by decide +kernel)
theorem phi1136 : Nat.totient 1136 = 560 := step (p := 2) (m := 568) (by decide +kernel) (by decide) phi568 (by decide +kernel)
theorem phi2272 : Nat.totient 2272 = 1120 := step (p := 2) (m := 1136) (by decide +kernel) (by decide) phi1136 (by decide +kernel)
theorem c2272 : Covered 2272 2273 := one (i := 2272) (by rw [phi2272]; decide)
theorem j2271x2273 : Covered 2271 2273 := join c2271 c2272
theorem j2269x2273 : Covered 2269 2273 := join j2269x2271 j2271x2273
theorem j2265x2273 : Covered 2265 2273 := join j2265x2269 j2269x2273
theorem j2258x2273 : Covered 2258 2273 := join j2258x2265 j2265x2273
theorem j2244x2273 : Covered 2244 2273 := join j2244x2258 j2258x2273
theorem j2215x2273 : Covered 2215 2273 := join j2215x2244 j2244x2273
theorem phi2273 : Nat.totient 2273 = 2272 := step (p := 2273) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2273 : Covered 2273 2274 := one (i := 2273) (by rw [phi2273]; decide)
theorem phi379 : Nat.totient 379 = 378 := step (p := 379) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1137 : Nat.totient 1137 = 756 := step (p := 3) (m := 379) (by decide +kernel) (by decide) phi379 (by decide +kernel)
theorem phi2274 : Nat.totient 2274 = 756 := step (p := 2) (m := 1137) (by decide +kernel) (by decide) phi1137 (by decide +kernel)
theorem c2274 : Covered 2274 2275 := one (i := 2274) (by rw [phi2274]; decide)
theorem phi455 : Nat.totient 455 = 288 := step (p := 5) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi2275 : Nat.totient 2275 = 1440 := step (p := 5) (m := 455) (by decide +kernel) (by decide) phi455 (by decide +kernel)
theorem c2275 : Covered 2275 2276 := one (i := 2275) (by rw [phi2275]; decide)
theorem j2274x2276 : Covered 2274 2276 := join c2274 c2275
theorem j2273x2276 : Covered 2273 2276 := join c2273 j2274x2276
theorem phi569 : Nat.totient 569 = 568 := step (p := 569) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1138 : Nat.totient 1138 = 568 := step (p := 2) (m := 569) (by decide +kernel) (by decide) phi569 (by decide +kernel)
theorem phi2276 : Nat.totient 2276 = 1136 := step (p := 2) (m := 1138) (by decide +kernel) (by decide) phi1138 (by decide +kernel)
theorem c2276 : Covered 2276 2277 := one (i := 2276) (by rw [phi2276]; decide)
theorem phi253 : Nat.totient 253 = 220 := step (p := 11) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi759 : Nat.totient 759 = 440 := step (p := 3) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
theorem phi2277 : Nat.totient 2277 = 1320 := step (p := 3) (m := 759) (by decide +kernel) (by decide) phi759 (by decide +kernel)
theorem c2277 : Covered 2277 2278 := one (i := 2277) (by rw [phi2277]; decide)
theorem j2276x2278 : Covered 2276 2278 := join c2276 c2277
theorem phi1139 : Nat.totient 1139 = 1056 := step (p := 17) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi2278 : Nat.totient 2278 = 1056 := step (p := 2) (m := 1139) (by decide +kernel) (by decide) phi1139 (by decide +kernel)
theorem c2278 : Covered 2278 2279 := one (i := 2278) (by rw [phi2278]; decide)
theorem phi2279 : Nat.totient 2279 = 2184 := step (p := 43) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem c2279 : Covered 2279 2280 := one (i := 2279) (by rw [phi2279]; decide)
theorem j2278x2280 : Covered 2278 2280 := join c2278 c2279
theorem j2276x2280 : Covered 2276 2280 := join j2276x2278 j2278x2280
theorem j2273x2280 : Covered 2273 2280 := join j2273x2276 j2276x2280
theorem phi95 : Nat.totient 95 = 72 := step (p := 5) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi285 : Nat.totient 285 = 144 := step (p := 3) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem phi570 : Nat.totient 570 = 144 := step (p := 2) (m := 285) (by decide +kernel) (by decide) phi285 (by decide +kernel)
theorem phi1140 : Nat.totient 1140 = 288 := step (p := 2) (m := 570) (by decide +kernel) (by decide) phi570 (by decide +kernel)
theorem phi2280 : Nat.totient 2280 = 576 := step (p := 2) (m := 1140) (by decide +kernel) (by decide) phi1140 (by decide +kernel)
theorem c2280 : Covered 2280 2281 := one (i := 2280) (by rw [phi2280]; decide)
theorem phi2281 : Nat.totient 2281 = 2280 := step (p := 2281) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2281 : Covered 2281 2282 := one (i := 2281) (by rw [phi2281]; decide)
theorem phi1141 : Nat.totient 1141 = 972 := step (p := 7) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi2282 : Nat.totient 2282 = 972 := step (p := 2) (m := 1141) (by decide +kernel) (by decide) phi1141 (by decide +kernel)
theorem c2282 : Covered 2282 2283 := one (i := 2282) (by rw [phi2282]; decide)
theorem j2281x2283 : Covered 2281 2283 := join c2281 c2282
theorem j2280x2283 : Covered 2280 2283 := join c2280 j2281x2283
theorem phi761 : Nat.totient 761 = 760 := step (p := 761) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2283 : Nat.totient 2283 = 1520 := step (p := 3) (m := 761) (by decide +kernel) (by decide) phi761 (by decide +kernel)
theorem c2283 : Covered 2283 2284 := one (i := 2283) (by rw [phi2283]; decide)
theorem phi571 : Nat.totient 571 = 570 := step (p := 571) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1142 : Nat.totient 1142 = 570 := step (p := 2) (m := 571) (by decide +kernel) (by decide) phi571 (by decide +kernel)
theorem phi2284 : Nat.totient 2284 = 1140 := step (p := 2) (m := 1142) (by decide +kernel) (by decide) phi1142 (by decide +kernel)
theorem c2284 : Covered 2284 2285 := one (i := 2284) (by rw [phi2284]; decide)
theorem j2283x2285 : Covered 2283 2285 := join c2283 c2284
theorem phi457 : Nat.totient 457 = 456 := step (p := 457) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2285 : Nat.totient 2285 = 1824 := step (p := 5) (m := 457) (by decide +kernel) (by decide) phi457 (by decide +kernel)
theorem c2285 : Covered 2285 2286 := one (i := 2285) (by rw [phi2285]; decide)
theorem phi381 : Nat.totient 381 = 252 := step (p := 3) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi1143 : Nat.totient 1143 = 756 := step (p := 3) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
theorem phi2286 : Nat.totient 2286 = 756 := step (p := 2) (m := 1143) (by decide +kernel) (by decide) phi1143 (by decide +kernel)
theorem c2286 : Covered 2286 2287 := one (i := 2286) (by rw [phi2286]; decide)
theorem j2285x2287 : Covered 2285 2287 := join c2285 c2286
theorem j2283x2287 : Covered 2283 2287 := join j2283x2285 j2285x2287
theorem j2280x2287 : Covered 2280 2287 := join j2280x2283 j2283x2287
theorem j2273x2287 : Covered 2273 2287 := join j2273x2280 j2280x2287
theorem phi2287 : Nat.totient 2287 = 2286 := step (p := 2287) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2287 : Covered 2287 2288 := one (i := 2287) (by rw [phi2287]; decide)
theorem phi286 : Nat.totient 286 = 120 := step (p := 2) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi572 : Nat.totient 572 = 240 := step (p := 2) (m := 286) (by decide +kernel) (by decide) phi286 (by decide +kernel)
theorem phi1144 : Nat.totient 1144 = 480 := step (p := 2) (m := 572) (by decide +kernel) (by decide) phi572 (by decide +kernel)
theorem phi2288 : Nat.totient 2288 = 960 := step (p := 2) (m := 1144) (by decide +kernel) (by decide) phi1144 (by decide +kernel)
theorem c2288 : Covered 2288 2289 := one (i := 2288) (by rw [phi2288]; decide)
theorem phi763 : Nat.totient 763 = 648 := step (p := 7) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi2289 : Nat.totient 2289 = 1296 := step (p := 3) (m := 763) (by decide +kernel) (by decide) phi763 (by decide +kernel)
theorem c2289 : Covered 2289 2290 := one (i := 2289) (by rw [phi2289]; decide)
theorem j2288x2290 : Covered 2288 2290 := join c2288 c2289
theorem j2287x2290 : Covered 2287 2290 := join c2287 j2288x2290
theorem phi229 : Nat.totient 229 = 228 := step (p := 229) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1145 : Nat.totient 1145 = 912 := step (p := 5) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi2290 : Nat.totient 2290 = 912 := step (p := 2) (m := 1145) (by decide +kernel) (by decide) phi1145 (by decide +kernel)
theorem c2290 : Covered 2290 2291 := one (i := 2290) (by rw [phi2290]; decide)
theorem phi2291 : Nat.totient 2291 = 2184 := step (p := 29) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem c2291 : Covered 2291 2292 := one (i := 2291) (by rw [phi2291]; decide)
theorem j2290x2292 : Covered 2290 2292 := join c2290 c2291
theorem phi573 : Nat.totient 573 = 380 := step (p := 3) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi1146 : Nat.totient 1146 = 380 := step (p := 2) (m := 573) (by decide +kernel) (by decide) phi573 (by decide +kernel)
theorem phi2292 : Nat.totient 2292 = 760 := step (p := 2) (m := 1146) (by decide +kernel) (by decide) phi1146 (by decide +kernel)
theorem c2292 : Covered 2292 2293 := one (i := 2292) (by rw [phi2292]; decide)
theorem phi2293 : Nat.totient 2293 = 2292 := step (p := 2293) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2293 : Covered 2293 2294 := one (i := 2293) (by rw [phi2293]; decide)
theorem j2292x2294 : Covered 2292 2294 := join c2292 c2293
theorem j2290x2294 : Covered 2290 2294 := join j2290x2292 j2292x2294
theorem j2287x2294 : Covered 2287 2294 := join j2287x2290 j2290x2294
theorem phi1147 : Nat.totient 1147 = 1080 := step (p := 31) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2294 : Nat.totient 2294 = 1080 := step (p := 2) (m := 1147) (by decide +kernel) (by decide) phi1147 (by decide +kernel)
theorem c2294 : Covered 2294 2295 := one (i := 2294) (by rw [phi2294]; decide)
theorem phi255 : Nat.totient 255 = 128 := step (p := 3) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi765 : Nat.totient 765 = 384 := step (p := 3) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem phi2295 : Nat.totient 2295 = 1152 := step (p := 3) (m := 765) (by decide +kernel) (by decide) phi765 (by decide +kernel)
theorem c2295 : Covered 2295 2296 := one (i := 2295) (by rw [phi2295]; decide)
theorem j2294x2296 : Covered 2294 2296 := join c2294 c2295
theorem phi287 : Nat.totient 287 = 240 := step (p := 7) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi574 : Nat.totient 574 = 240 := step (p := 2) (m := 287) (by decide +kernel) (by decide) phi287 (by decide +kernel)
theorem phi1148 : Nat.totient 1148 = 480 := step (p := 2) (m := 574) (by decide +kernel) (by decide) phi574 (by decide +kernel)
theorem phi2296 : Nat.totient 2296 = 960 := step (p := 2) (m := 1148) (by decide +kernel) (by decide) phi1148 (by decide +kernel)
theorem c2296 : Covered 2296 2297 := one (i := 2296) (by rw [phi2296]; decide)
theorem phi2297 : Nat.totient 2297 = 2296 := step (p := 2297) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2297 : Covered 2297 2298 := one (i := 2297) (by rw [phi2297]; decide)
theorem j2296x2298 : Covered 2296 2298 := join c2296 c2297
theorem j2294x2298 : Covered 2294 2298 := join j2294x2296 j2296x2298
theorem phi383 : Nat.totient 383 = 382 := step (p := 383) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1149 : Nat.totient 1149 = 764 := step (p := 3) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
theorem phi2298 : Nat.totient 2298 = 764 := step (p := 2) (m := 1149) (by decide +kernel) (by decide) phi1149 (by decide +kernel)
theorem c2298 : Covered 2298 2299 := one (i := 2298) (by rw [phi2298]; decide)
theorem phi209 : Nat.totient 209 = 180 := step (p := 11) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi2299 : Nat.totient 2299 = 1980 := step (p := 11) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem c2299 : Covered 2299 2300 := one (i := 2299) (by rw [phi2299]; decide)
theorem j2298x2300 : Covered 2298 2300 := join c2298 c2299
theorem phi115 : Nat.totient 115 = 88 := step (p := 5) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi575 : Nat.totient 575 = 440 := step (p := 5) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem phi1150 : Nat.totient 1150 = 440 := step (p := 2) (m := 575) (by decide +kernel) (by decide) phi575 (by decide +kernel)
theorem phi2300 : Nat.totient 2300 = 880 := step (p := 2) (m := 1150) (by decide +kernel) (by decide) phi1150 (by decide +kernel)
theorem c2300 : Covered 2300 2301 := one (i := 2300) (by rw [phi2300]; decide)
theorem phi767 : Nat.totient 767 = 696 := step (p := 13) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2301 : Nat.totient 2301 = 1392 := step (p := 3) (m := 767) (by decide +kernel) (by decide) phi767 (by decide +kernel)
theorem c2301 : Covered 2301 2302 := one (i := 2301) (by rw [phi2301]; decide)
theorem j2300x2302 : Covered 2300 2302 := join c2300 c2301
theorem j2298x2302 : Covered 2298 2302 := join j2298x2300 j2300x2302
theorem j2294x2302 : Covered 2294 2302 := join j2294x2298 j2298x2302
theorem j2287x2302 : Covered 2287 2302 := join j2287x2294 j2294x2302
theorem j2273x2302 : Covered 2273 2302 := join j2273x2287 j2287x2302
theorem phi1151 : Nat.totient 1151 = 1150 := step (p := 1151) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2302 : Nat.totient 2302 = 1150 := step (p := 2) (m := 1151) (by decide +kernel) (by decide) phi1151 (by decide +kernel)
theorem c2302 : Covered 2302 2303 := one (i := 2302) (by rw [phi2302]; decide)
theorem phi329 : Nat.totient 329 = 276 := step (p := 7) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi2303 : Nat.totient 2303 = 1932 := step (p := 7) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem c2303 : Covered 2303 2304 := one (i := 2303) (by rw [phi2303]; decide)
theorem phi18 : Nat.totient 18 = 6 := step (p := 2) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem phi36 : Nat.totient 36 = 12 := step (p := 2) (m := 18) (by decide +kernel) (by decide) phi18 (by decide +kernel)
theorem phi72 : Nat.totient 72 = 24 := step (p := 2) (m := 36) (by decide +kernel) (by decide) phi36 (by decide +kernel)
theorem phi144 : Nat.totient 144 = 48 := step (p := 2) (m := 72) (by decide +kernel) (by decide) phi72 (by decide +kernel)
theorem phi288 : Nat.totient 288 = 96 := step (p := 2) (m := 144) (by decide +kernel) (by decide) phi144 (by decide +kernel)
theorem phi576 : Nat.totient 576 = 192 := step (p := 2) (m := 288) (by decide +kernel) (by decide) phi288 (by decide +kernel)
theorem phi1152 : Nat.totient 1152 = 384 := step (p := 2) (m := 576) (by decide +kernel) (by decide) phi576 (by decide +kernel)
theorem phi2304 : Nat.totient 2304 = 768 := step (p := 2) (m := 1152) (by decide +kernel) (by decide) phi1152 (by decide +kernel)
theorem c2304 : Covered 2304 2305 := one (i := 2304) (by rw [phi2304]; decide)
theorem j2303x2305 : Covered 2303 2305 := join c2303 c2304
theorem j2302x2305 : Covered 2302 2305 := join c2302 j2303x2305
theorem phi461 : Nat.totient 461 = 460 := step (p := 461) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2305 : Nat.totient 2305 = 1840 := step (p := 5) (m := 461) (by decide +kernel) (by decide) phi461 (by decide +kernel)
theorem c2305 : Covered 2305 2306 := one (i := 2305) (by rw [phi2305]; decide)
theorem phi1153 : Nat.totient 1153 = 1152 := step (p := 1153) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2306 : Nat.totient 2306 = 1152 := step (p := 2) (m := 1153) (by decide +kernel) (by decide) phi1153 (by decide +kernel)
theorem c2306 : Covered 2306 2307 := one (i := 2306) (by rw [phi2306]; decide)
theorem j2305x2307 : Covered 2305 2307 := join c2305 c2306
theorem phi769 : Nat.totient 769 = 768 := step (p := 769) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2307 : Nat.totient 2307 = 1536 := step (p := 3) (m := 769) (by decide +kernel) (by decide) phi769 (by decide +kernel)
theorem c2307 : Covered 2307 2308 := one (i := 2307) (by rw [phi2307]; decide)
theorem phi577 : Nat.totient 577 = 576 := step (p := 577) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1154 : Nat.totient 1154 = 576 := step (p := 2) (m := 577) (by decide +kernel) (by decide) phi577 (by decide +kernel)
theorem phi2308 : Nat.totient 2308 = 1152 := step (p := 2) (m := 1154) (by decide +kernel) (by decide) phi1154 (by decide +kernel)
theorem c2308 : Covered 2308 2309 := one (i := 2308) (by rw [phi2308]; decide)
theorem j2307x2309 : Covered 2307 2309 := join c2307 c2308
theorem j2305x2309 : Covered 2305 2309 := join j2305x2307 j2307x2309
theorem j2302x2309 : Covered 2302 2309 := join j2302x2305 j2305x2309
theorem phi2309 : Nat.totient 2309 = 2308 := step (p := 2309) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2309 : Covered 2309 2310 := one (i := 2309) (by rw [phi2309]; decide)
theorem phi385 : Nat.totient 385 = 240 := step (p := 5) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi1155 : Nat.totient 1155 = 480 := step (p := 3) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
theorem phi2310 : Nat.totient 2310 = 480 := step (p := 2) (m := 1155) (by decide +kernel) (by decide) phi1155 (by decide +kernel)
theorem c2310 : Covered 2310 2311 := one (i := 2310) (by rw [phi2310]; decide)
theorem phi2311 : Nat.totient 2311 = 2310 := step (p := 2311) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem c2311 : Covered 2311 2312 := one (i := 2311) (by rw [phi2311]; decide)
theorem j2310x2312 : Covered 2310 2312 := join c2310 c2311
theorem j2309x2312 : Covered 2309 2312 := join c2309 j2310x2312
theorem phi289 : Nat.totient 289 = 272 := step (p := 17) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi578 : Nat.totient 578 = 272 := step (p := 2) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem phi1156 : Nat.totient 1156 = 544 := step (p := 2) (m := 578) (by decide +kernel) (by decide) phi578 (by decide +kernel)
theorem phi2312 : Nat.totient 2312 = 1088 := step (p := 2) (m := 1156) (by decide +kernel) (by decide) phi1156 (by decide +kernel)
theorem c2312 : Covered 2312 2313 := one (i := 2312) (by rw [phi2312]; decide)
theorem phi257 : Nat.totient 257 = 256 := step (p := 257) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi771 : Nat.totient 771 = 512 := step (p := 3) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
theorem phi2313 : Nat.totient 2313 = 1536 := step (p := 3) (m := 771) (by decide +kernel) (by decide) phi771 (by decide +kernel)
theorem c2313 : Covered 2313 2314 := one (i := 2313) (by rw [phi2313]; decide)
theorem j2312x2314 : Covered 2312 2314 := join c2312 c2313
theorem phi1157 : Nat.totient 1157 = 1056 := step (p := 13) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi2314 : Nat.totient 2314 = 1056 := step (p := 2) (m := 1157) (by decide +kernel) (by decide) phi1157 (by decide +kernel)
theorem c2314 : Covered 2314 2315 := one (i := 2314) (by rw [phi2314]; decide)
theorem phi463 : Nat.totient 463 = 462 := step (p := 463) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2315 : Nat.totient 2315 = 1848 := step (p := 5) (m := 463) (by decide +kernel) (by decide) phi463 (by decide +kernel)
theorem c2315 : Covered 2315 2316 := one (i := 2315) (by rw [phi2315]; decide)
theorem j2314x2316 : Covered 2314 2316 := join c2314 c2315
theorem j2312x2316 : Covered 2312 2316 := join j2312x2314 j2314x2316
theorem j2309x2316 : Covered 2309 2316 := join j2309x2312 j2312x2316
theorem j2302x2316 : Covered 2302 2316 := join j2302x2309 j2309x2316
theorem phi579 : Nat.totient 579 = 384 := step (p := 3) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi1158 : Nat.totient 1158 = 384 := step (p := 2) (m := 579) (by decide +kernel) (by decide) phi579 (by decide +kernel)
theorem phi2316 : Nat.totient 2316 = 768 := step (p := 2) (m := 1158) (by decide +kernel) (by decide) phi1158 (by decide +kernel)
theorem c2316 : Covered 2316 2317 := one (i := 2316) (by rw [phi2316]; decide)
theorem phi331 : Nat.totient 331 = 330 := step (p := 331) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2317 : Nat.totient 2317 = 1980 := step (p := 7) (m := 331) (by decide +kernel) (by decide) phi331 (by decide +kernel)
theorem c2317 : Covered 2317 2318 := one (i := 2317) (by rw [phi2317]; decide)
theorem phi1159 : Nat.totient 1159 = 1080 := step (p := 19) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi2318 : Nat.totient 2318 = 1080 := step (p := 2) (m := 1159) (by decide +kernel) (by decide) phi1159 (by decide +kernel)
theorem c2318 : Covered 2318 2319 := one (i := 2318) (by rw [phi2318]; decide)
theorem j2317x2319 : Covered 2317 2319 := join c2317 c2318
theorem j2316x2319 : Covered 2316 2319 := join c2316 j2317x2319
theorem phi773 : Nat.totient 773 = 772 := step (p := 773) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2319 : Nat.totient 2319 = 1544 := step (p := 3) (m := 773) (by decide +kernel) (by decide) phi773 (by decide +kernel)
theorem c2319 : Covered 2319 2320 := one (i := 2319) (by rw [phi2319]; decide)
theorem phi290 : Nat.totient 290 = 112 := step (p := 2) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi580 : Nat.totient 580 = 224 := step (p := 2) (m := 290) (by decide +kernel) (by decide) phi290 (by decide +kernel)
theorem phi1160 : Nat.totient 1160 = 448 := step (p := 2) (m := 580) (by decide +kernel) (by decide) phi580 (by decide +kernel)
theorem phi2320 : Nat.totient 2320 = 896 := step (p := 2) (m := 1160) (by decide +kernel) (by decide) phi1160 (by decide +kernel)
theorem c2320 : Covered 2320 2321 := one (i := 2320) (by rw [phi2320]; decide)
theorem j2319x2321 : Covered 2319 2321 := join c2319 c2320
theorem phi2321 : Nat.totient 2321 = 2100 := step (p := 11) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem c2321 : Covered 2321 2322 := one (i := 2321) (by rw [phi2321]; decide)
theorem phi129 : Nat.totient 129 = 84 := step (p := 3) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi387 : Nat.totient 387 = 252 := step (p := 3) (m := 129) (by decide +kernel) (by decide) phi129 (by decide +kernel)
theorem phi1161 : Nat.totient 1161 = 756 := step (p := 3) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem phi2322 : Nat.totient 2322 = 756 := step (p := 2) (m := 1161) (by decide +kernel) (by decide) phi1161 (by decide +kernel)
theorem c2322 : Covered 2322 2323 := one (i := 2322) (by rw [phi2322]; decide)
theorem j2321x2323 : Covered 2321 2323 := join c2321 c2322
theorem j2319x2323 : Covered 2319 2323 := join j2319x2321 j2321x2323
theorem j2316x2323 : Covered 2316 2323 := join j2316x2319 j2319x2323
theorem phi2323 : Nat.totient 2323 = 2200 := step (p := 23) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem c2323 : Covered 2323 2324 := one (i := 2323) (by rw [phi2323]; decide)
theorem phi581 : Nat.totient 581 = 492 := step (p := 7) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi1162 : Nat.totient 1162 = 492 := step (p := 2) (m := 581) (by decide +kernel) (by decide) phi581 (by decide +kernel)
theorem phi2324 : Nat.totient 2324 = 984 := step (p := 2) (m := 1162) (by decide +kernel) (by decide) phi1162 (by decide +kernel)
theorem c2324 : Covered 2324 2325 := one (i := 2324) (by rw [phi2324]; decide)
theorem j2323x2325 : Covered 2323 2325 := join c2323 c2324
theorem phi155 : Nat.totient 155 = 120 := step (p := 5) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi775 : Nat.totient 775 = 600 := step (p := 5) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem phi2325 : Nat.totient 2325 = 1200 := step (p := 3) (m := 775) (by decide +kernel) (by decide) phi775 (by decide +kernel)
theorem c2325 : Covered 2325 2326 := one (i := 2325) (by rw [phi2325]; decide)
theorem phi1163 : Nat.totient 1163 = 1162 := step (p := 1163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2326 : Nat.totient 2326 = 1162 := step (p := 2) (m := 1163) (by decide +kernel) (by decide) phi1163 (by decide +kernel)

end GoldbachEnergy.LowerDenominators

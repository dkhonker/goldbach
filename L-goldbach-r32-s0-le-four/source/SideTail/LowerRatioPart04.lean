module

public import SideTail.LowerRatioPart03

@[expose] public section
namespace GoldbachEnergy.LowerDenominators
theorem c2326 : Covered 2326 2327 := one (i := 2326) (by rw [phi2326]; decide)
theorem j2325x2327 : Covered 2325 2327 := join c2325 c2326
theorem j2323x2327 : Covered 2323 2327 := join j2323x2325 j2325x2327
theorem phi2327 : Nat.totient 2327 = 2136 := step (p := 13) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem c2327 : Covered 2327 2328 := one (i := 2327) (by rw [phi2327]; decide)
theorem phi291 : Nat.totient 291 = 192 := step (p := 3) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi582 : Nat.totient 582 = 192 := step (p := 2) (m := 291) (by decide +kernel) (by decide) phi291 (by decide +kernel)
theorem phi1164 : Nat.totient 1164 = 384 := step (p := 2) (m := 582) (by decide +kernel) (by decide) phi582 (by decide +kernel)
theorem phi2328 : Nat.totient 2328 = 768 := step (p := 2) (m := 1164) (by decide +kernel) (by decide) phi1164 (by decide +kernel)
theorem c2328 : Covered 2328 2329 := one (i := 2328) (by rw [phi2328]; decide)
theorem j2327x2329 : Covered 2327 2329 := join c2327 c2328
theorem phi2329 : Nat.totient 2329 = 2176 := step (p := 17) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem c2329 : Covered 2329 2330 := one (i := 2329) (by rw [phi2329]; decide)
theorem phi233 : Nat.totient 233 = 232 := step (p := 233) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1165 : Nat.totient 1165 = 928 := step (p := 5) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem phi2330 : Nat.totient 2330 = 928 := step (p := 2) (m := 1165) (by decide +kernel) (by decide) phi1165 (by decide +kernel)
theorem c2330 : Covered 2330 2331 := one (i := 2330) (by rw [phi2330]; decide)
theorem j2329x2331 : Covered 2329 2331 := join c2329 c2330
theorem j2327x2331 : Covered 2327 2331 := join j2327x2329 j2329x2331
theorem j2323x2331 : Covered 2323 2331 := join j2323x2327 j2327x2331
theorem j2316x2331 : Covered 2316 2331 := join j2316x2323 j2323x2331
theorem j2302x2331 : Covered 2302 2331 := join j2302x2316 j2316x2331
theorem j2273x2331 : Covered 2273 2331 := join j2273x2302 j2302x2331
theorem j2215x2331 : Covered 2215 2331 := join j2215x2273 j2273x2331
theorem j2100x2331 : Covered 2100 2331 := join j2100x2215 j2215x2331

end GoldbachEnergy.LowerDenominators

import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells09
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 589826 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 598018 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r2 : PrimeFactorsIn value 606210 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r3 : PrimeFactorsIn value 614402 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r4 : PrimeFactorsIn value 622594 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r5 : PrimeFactorsIn value 630786 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r6 : PrimeFactorsIn value 638978 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r7 : PrimeFactorsIn value 647170 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
theorem sound : PrimeFactorsIn value 589826 65536 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (r0) r1) r2) r3) r4) r5) r6) r7
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells09

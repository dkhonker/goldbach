import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells11
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 720898 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 729090 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r2 : PrimeFactorsIn value 737282 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r3 : PrimeFactorsIn value 745474 4096 :=
  factorsOfPower (e:=751254) (k:=12) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r4 : PrimeFactorsIn value 749570 1024 :=
  factorsOfPower (e:=751254) (k:=10) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r5 : PrimeFactorsIn value 750594 512 :=
  factorsOfPower (e:=751254) (k:=9) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r6 : PrimeFactorsIn value 751106 128 :=
  factorsOfPower (e:=751254) (k:=7) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r7 : PrimeFactorsIn value 751234 16 :=
  factorsOfPower (e:=751254) (k:=4) (by decide +kernel)
theorem sound : PrimeFactorsIn value 720898 30352 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (r0) r1) r2) r3) r4) r5) r6) r7
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells11

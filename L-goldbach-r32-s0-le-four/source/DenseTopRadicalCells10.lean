import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells10
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 655362 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 663554 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r2 : PrimeFactorsIn value 671746 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r3 : PrimeFactorsIn value 679938 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r4 : PrimeFactorsIn value 688130 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r5 : PrimeFactorsIn value 696322 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r6 : PrimeFactorsIn value 704514 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r7 : PrimeFactorsIn value 712706 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
theorem sound : PrimeFactorsIn value 655362 65536 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (r0) r1) r2) r3) r4) r5) r6) r7
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells10

import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells08
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 524290 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 532482 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r2 : PrimeFactorsIn value 540674 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r3 : PrimeFactorsIn value 548866 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r4 : PrimeFactorsIn value 557058 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r5 : PrimeFactorsIn value 565250 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r6 : PrimeFactorsIn value 573442 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r7 : PrimeFactorsIn value 581634 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
theorem sound : PrimeFactorsIn value 524290 65536 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (r0) r1) r2) r3) r4) r5) r6) r7
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells08

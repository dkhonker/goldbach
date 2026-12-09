import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells07
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 458754 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 466946 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r2 : PrimeFactorsIn value 475138 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r3 : PrimeFactorsIn value 483330 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r4 : PrimeFactorsIn value 491522 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r5 : PrimeFactorsIn value 499714 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r6 : PrimeFactorsIn value 507906 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r7 : PrimeFactorsIn value 516098 8192 :=
  factorsOfPower (e:=751254) (k:=13) (by decide +kernel)
theorem sound : PrimeFactorsIn value 458754 65536 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (r0) r1) r2) r3) r4) r5) r6) r7
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells07

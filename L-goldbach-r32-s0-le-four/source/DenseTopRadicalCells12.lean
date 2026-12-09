import DenseRadicalRange
import DenseTopRadicalValue
namespace R32S0Four.Dense.TopRadical.DenseTopRadicalCells12
set_option maxRecDepth 2048 in
private theorem r0 : PrimeFactorsIn value 751250 4 :=
  factorsOfPower (e:=751254) (k:=2) (by decide +kernel)
set_option maxRecDepth 2048 in
private theorem r1 : PrimeFactorsIn value 751254 1 :=
  factorsOfPower (e:=751254) (k:=0) (by decide +kernel)
theorem sound : PrimeFactorsIn value 751250 5 := joinFactors (r0) r1
end R32S0Four.Dense.TopRadical.DenseTopRadicalCells12

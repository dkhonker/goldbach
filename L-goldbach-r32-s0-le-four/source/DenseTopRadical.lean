import DenseTopRadicalCells00
import DenseTopRadicalCells01
import DenseTopRadicalCells02
import DenseTopRadicalCells03
import DenseTopRadicalCells04
import DenseTopRadicalCells05
import DenseTopRadicalCells06
import DenseTopRadicalCells07
import DenseTopRadicalCells08
import DenseTopRadicalCells09
import DenseTopRadicalCells10
import DenseTopRadicalCells11
import DenseTopRadicalCells12
namespace R32S0Four.Dense.TopRadical
private theorem covered : PrimeFactorsIn value 2 751253 := joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (joinFactors (DenseTopRadicalCells00.sound) DenseTopRadicalCells01.sound) DenseTopRadicalCells02.sound) DenseTopRadicalCells03.sound) DenseTopRadicalCells04.sound) DenseTopRadicalCells05.sound) DenseTopRadicalCells06.sound) DenseTopRadicalCells07.sound) DenseTopRadicalCells08.sound) DenseTopRadicalCells09.sound) DenseTopRadicalCells10.sound) DenseTopRadicalCells11.sound) DenseTopRadicalCells12.sound
theorem sound : BankSound 751254 value := by
  intro p hp hle
  exact covered p hp hp.two_le (by omega)
#print axioms sound
end R32S0Four.Dense.TopRadical

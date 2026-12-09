import DenseSieveRange
import DenseShared23Bits
namespace R32S0Four.Dense.DenseShared23.DenseShared23Trial044
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem sound : Clear bits 16777216 24 5632 128 := clear_of_tests (by decide +kernel)
end R32S0Four.Dense.DenseShared23.DenseShared23Trial044

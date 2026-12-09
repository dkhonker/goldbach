import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM006L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3f712bf9820af01c17deda3f8b38ff03bbededc39a70bb3470ade2337fad84fd4e7762851dc50968e9c20532c8f664f126c811bc8e2a831b2bf6234febdc15577840ce84111ca1e93942666ba944d40a4da3f633344465c4c0eb4805d65e162bed594e5a78992cd117efa22cbf740a6d07fac7cfebbc1e895c3873126dbde48e9a290880d1adc6032fac44cbc9890e020b858c151d882508d8438f705ccb80840100d74b015e9d
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((60431532034+2*8388608*105*j.val)+2*i) ∨ Two ((60431532034+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=60431532034) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM006L13

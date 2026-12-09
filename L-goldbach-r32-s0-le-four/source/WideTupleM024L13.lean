import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM024L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1df7567b1e74f1b9edd95cffadd917598746a6aa9ccad718fa36b024db5fbf15ba7ddf72153eddc4d5936d3aa56354e96d697eafd28345a3d149422fea794ec4ed44d9c8e472408b63715cc67fad8784d4f970cddc964ba25a07092ceda21ddb1886350a27678be2c9e0e191a0229aced5339eaa38d191f4f4a2332f4173aa80d4a8d7d141a7a473146825fd3a8bd14596467d2b90aa5655a8a8e8c925a1f1eb1fc29820402124803784
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((218976223234+2*8388608*105*j.val)+2*i) ∨ Two ((218976223234+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=218976223234) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM024L13

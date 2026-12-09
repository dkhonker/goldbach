import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM018L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f90c23ed4c9fd6bd2ee0819b6303f6c4fa6afb3acf0b65982c231ea50e37389c37ff3855deafa322def4cabbb89d7339cad3628d9b1d1b2879b5c61e6a96f3d442b19c1bb52b23ca55264ca21f48bb89d13c7fdf0c72bdacc271f8d4d9dfed864e1b0175b5e3682b4a655534b9a863515089f89fd1453d54a2726114be6ea95bd1516fa9a23b6c346b36613e54bf7c6169c062abb0e36271c694ec8d01ee155114187a5c1d9a8014208
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((166127992834+2*8388608*105*j.val)+2*i) ∨ Two ((166127992834+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=166127992834) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM018L13

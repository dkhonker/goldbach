import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM001L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1ea4fbbd1879731fdddee20fb94a47724596dcb64d9cc03abb8bb562e7e95739d0a4619752ff268a1e189d3c185e97b81f2ed922db9c44b4b8a559299ab0041d266309e1c5d360db261024cbd6268e1174fd1ae9e37853b7e5b743ab4e872e5ccce7b9723170b078c6d22554bc2295e2d500a549b30ad26a8023a6ea3e50587b8d48f31aa9e108f3a2d82714768b685c9620b12bcf08523d9893f379247471ea9e637600c6e142050349
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((16391340034+2*8388608*105*j.val)+2*i) ∨ Two ((16391340034+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=16391340034) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM001L13

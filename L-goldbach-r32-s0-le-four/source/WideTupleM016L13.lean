import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM016L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 60 0xff6819f1cef3c8407f870f0eeff6bd7e42baae71f1427ddf03e9b794375028f6778cfcdfa67892a33107c961563fa7a9e1421af2798974e7f729a5bcd2f7a6a58a71c8628e8e1e831131a61b27f40ef1c7868a8ed5825c9a8238c281693b96d1e2917e921a8f066511ce69db7692d801a5268d49348e83c45505831a077533ff57c70fdf8d72b915dede1dc562347a0061cad0beb81160d3a2705dc384ea85e0b70a29f20ea048067ca0033a8
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((148511916034+2*8388608*105*j.val)+2*i) ∨ Two ((148511916034+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=148511916034) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM016L13

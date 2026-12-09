import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM002L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 61 0x7dcbecf1c1d3e33f0fb798af6e220ea7e37cb5dd36496bea5bd6cff0ed969c0b092fc60adb0b9895370378ada798d7945aae5b0f56b0fa9035bd10747a095873c586a6e17fcbd93693d00f1378ba1942fc258c381ef4303675a020623f275d78bf42eed58dc4c9eb79c176bea36cd56b59a7ff2ea6bc5ba036b6af194a8bb282c7947636c87df25010dca00a31314834603accbc4d996b9a826b0fe434a406e3580cdb3d13eaca15c2ec1bc5701f7c1
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((25199378434+2*8388608*105*j.val)+2*i) ∨ Two ((25199378434+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=25199378434) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM002L13

import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM014L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 60 0xff3bf7fab8dff4804fc39e9f83c6be8b97bc31baf6370eec1e73cd09fb7a7d26f0391dd00a7b730cf4c464e62281c7ed218e5d52e99135b965aac0b874c709289a8a5123599b739f25d8de3b6c0c6ddd88d42071a4a423367dc6435f88b42f10700e175ce3f22e074ce94c4a9097639daeaddc5ab6c4aedbad0ab39a0027e3ef0886a2934c42c51817ee26a87e498bbc8dc3b10348b1dc966268b7c4ca19069ec40b39400827d00f64d0198fd
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((130895839234+2*8388608*105*j.val)+2*i) ∨ Two ((130895839234+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=130895839234) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM014L13

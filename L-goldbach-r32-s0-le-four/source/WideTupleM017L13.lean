import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM017L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f81fdba5c506df48fd7a6bdae8ea755d0169ef3dd0b7ef953f1f2042a63bffbc485af84d19f06e1dde74deb3565f5aa14eb036a533c49a66fcf3ab7466e2a9cb3d3f964f4b142fde1ba2f42e1ea7ffdfcff41c9f8ff1bc3e6b7242ead8547da503834025a5d8772adc0814071a265eac4c1a1e7bbe74f6af21c112237261a6957c4caf411434ae27329c45c37889aa2910e7b20d8fa4073a47da840a628d0e4de21570a81819800a8f4
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((157319954434+2*8388608*105*j.val)+2*i) ∨ Two ((157319954434+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=157319954434) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM017L13

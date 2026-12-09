import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM009L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3d8a96f7ddfee671cbcb2d937defbecfba0d7276da7201341a15e7d1c1cee2a99a39d31e8a962a6bbc48c637f00d2fb2935b5463aed1eb5bd0268bdc24fafa39d75391fa6ae24827bd08df7399ace4d87dc97e6b7c1fe6e450adc58899ad362d339756ec3eaa05b541e2e27f0974b83668143f8fe3149f18d7392654722d40cbc0117e5e52a80ac4c9c9c91faf121e8d212c963d0d5c7641f8c0adb16f91013b34c22792840fa2
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((86855647234+2*8388608*105*j.val)+2*i) ∨ Two ((86855647234+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=86855647234) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM009L13

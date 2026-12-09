import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM011L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3dae14f99065f305dddedabbb42736ed996db969fb0aa3b27899627055c0a8c7752912de032d873fdb07f396098a2a78f35410a2a7125523a15a4308947cc048b923d0482e60785b3f8e68790724ec2265bf54b36db316d66c2d7920d888c5ad423752e6e6949a4d289662358523cbbc476ba0ce8a011d13392e340a50f47ca1ad21133951e59903c97485ef800a2e5013afb42647984b029080cf40f59d61d511c2983283b66e
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((104471724034+2*8388608*105*j.val)+2*i) ∨ Two ((104471724034+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=104471724034) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM011L13

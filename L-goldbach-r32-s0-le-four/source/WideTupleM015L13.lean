import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM015L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f7dd77e40237af064f478a5e3f987b77ddf6e66fe2b04fc16cfb795536acffbd36afba3535738fee5ef768bd516f63825abd85b50e0dea1afe524f946378b5468a3988fb7f077731c94fc3902af6ffc00dbf6f19b884306c0458633aa174852404ba3b74a469f56801c90f51bd1e18283be95275f28cd42e196f0ed2d2bec5431b4a4bb79468d724115a384bd45fc910bc1000e84601b74502514a82b79b04da1e04e7080769100730b
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((139703877634+2*8388608*105*j.val)+2*i) ∨ Two ((139703877634+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=139703877634) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM015L13

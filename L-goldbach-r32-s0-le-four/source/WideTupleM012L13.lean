import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM012L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f0bc4bd71e5f606b1d4d171a4f9cf404f7e4ab3cbf9eb37b61caf67175d0c73b03ee75d8906b139ed56d19a4c9eb4882ee8f629cdaa488f7abf15a9a62abbf442c8083d321028455fbc443f4d9d75c08ce9422dd1af3b910446f7230de61d9a5a53b4686364fd24aeea4d32f04a414ef4739fa8187b8efe851cd7e737cc106c5610a370a944f58237818457320810eb8f5a521d8916382198611990ac581144d2622d47814340011253
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((113279762434+2*8388608*105*j.val)+2*i) ∨ Two ((113279762434+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=113279762434) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM012L13

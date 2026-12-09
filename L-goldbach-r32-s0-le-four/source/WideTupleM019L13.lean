import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM019L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f33293aa5bdf370bedafe53a1b68b3f45567000ec8888b8569aefc734df31fcaddb355abb76ae9645093aaa0ec0f37de466682fcb109c958b011e771a32f7bc56dbc87fdad0dc72a1801342383a7f4abafe4bc9e570fb9c0876a3280d15c858f2eeb1643d60ab1abcf16569be7a6fd404c8f9e98feb5191561e778f3af650749e0ce2ee117c3df28b9e0489e105ebf78bace715c52e1bccf02b042831c05059472071e9c0df6801831e
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((174936031234+2*8388608*105*j.val)+2*i) ∨ Two ((174936031234+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=174936031234) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM019L13
